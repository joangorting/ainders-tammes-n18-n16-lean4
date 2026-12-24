#!/usr/bin/env bash
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH || true

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
TRACK_DIR="$(cd "$SCRIPT_DIR/.." && pwd -P)"
ROOT="$TRACK_DIR/repo"

# Reject excess arguments or --force in any position
for arg in "$@"; do
  if [ "$arg" = "--force" ]; then
    echo "ERROR: --force is disabled for safety; please supply a single fresh nonexistent output directory." >&2
    exit 1
  fi
done
if [ "$#" -gt 1 ]; then
  echo "ERROR: Expected at most one argument (fresh output directory), got $#." >&2
  exit 1
fi

RAW_OUT="${1:-$TRACK_DIR/verify_local}"
if [ -e "$RAW_OUT" ] || [ -L "$RAW_OUT" ]; then
  echo "ERROR: Output path '$RAW_OUT' already exists. Specify a fresh nonexistent output directory." >&2
  exit 1
fi
PARENT_DIR="$(dirname "$RAW_OUT")"
if [ ! -d "$PARENT_DIR" ]; then
  echo "ERROR: Parent directory '$PARENT_DIR' of output path '$RAW_OUT' does not exist." >&2
  exit 1
fi
CANON_PARENT="$(cd "$PARENT_DIR" && pwd -P)"
CANDIDATE_OUT="$CANON_PARENT/$(basename "$RAW_OUT")"
# Filesystem-identity ancestor check (safe on case-insensitive APFS/HFS+ and case-sensitive filesystems)
CHK_DIR="$CANON_PARENT"
while true; do
  if [ "$CHK_DIR" -ef "$ROOT" ]; then
    echo "ERROR: Refusing output directory inside repository tree '$ROOT': '$CANDIDATE_OUT'." >&2
    exit 1
  fi
  NEXT_DIR="$(dirname "$CHK_DIR")"
  if [ "$NEXT_DIR" = "$CHK_DIR" ]; then
    break
  fi
  CHK_DIR="$NEXT_DIR"
done

# Resolve any executable path (including relative overrides) to an absolute path BEFORE cd "$ROOT"
resolve_abs_exec() {
  local raw="$1"
  if [ -z "$raw" ]; then
    echo ""
    return 0
  fi
  if [[ "$raw" == */* ]]; then
    local d
    d="$(dirname "$raw")"
    if [ ! -d "$d" ]; then
      echo ""
      return 0
    fi
    echo "$(cd "$d" && pwd -P)/$(basename "$raw")"
  else
    command -v "$raw" || echo ""
  fi
}

DEFAULT_TC="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
RAW_TC="${LEAN_TOOLCHAIN_DIR:-$DEFAULT_TC}"
if [ ! -d "$RAW_TC" ]; then
  echo "ERROR: Lean toolchain directory not found: '$RAW_TC'" >&2
  exit 1
fi
TOOLCHAIN_DIR="$(cd "$RAW_TC" && pwd -P)"
TOOLCHAIN="$TOOLCHAIN_DIR/bin"
export PATH="$TOOLCHAIN:$PATH"

LAKE_BIN="$(resolve_abs_exec "$TOOLCHAIN/lake")"
LEAN_BIN="$(resolve_abs_exec "$TOOLCHAIN/lean")"
LEANCHECKER_BIN="$(resolve_abs_exec "$TOOLCHAIN/leanchecker")"
LEANEXPORT_BIN="$(resolve_abs_exec "$TOOLCHAIN/leanexport")"
CHECK_LEAN_SRC="$TOOLCHAIN_DIR/src/lean/lake/Lake/CLI/Check.lean"
UV_BIN="$(resolve_abs_exec "${UV_BIN:-$(command -v uv || echo "$HOME/.local/bin/uv")}")"
NANODA_BIN="$(resolve_abs_exec "${NANODA_BIN:-nanoda_bin}")"
CONRON_BIN="$(resolve_abs_exec "${CONRON_BIN:-con-ron}")"
PYTHON3_BIN="$(resolve_abs_exec "python3")"
SHASUM_BIN="$(resolve_abs_exec "shasum")"

# Validate every resolved absolute executable as a regular executable file BEFORE creating output or cleaning .lake/build
for req_bin in "$LAKE_BIN" "$LEAN_BIN" "$LEANCHECKER_BIN" "$LEANEXPORT_BIN" "$UV_BIN" "$NANODA_BIN" "$CONRON_BIN" "$PYTHON3_BIN" "$SHASUM_BIN"; do
  if [ -z "$req_bin" ] || [[ "$req_bin" != /* ]] || [ ! -f "$req_bin" ] || [ ! -x "$req_bin" ]; then
    echo "ERROR: Required executable not found or not an executable regular file: '${req_bin:-<empty>}'" >&2
    exit 1
  fi
done
if [ ! -f "$CHECK_LEAN_SRC" ]; then
  echo "ERROR: Required Lake Check.lean source file not found: '$CHECK_LEAN_SRC'" >&2
  exit 1
fi

# Atomic directory creation at validated canonical path
mkdir "$CANDIDATE_OUT"
OUT="$(cd "$CANDIDATE_OUT" && pwd -P)"
if [ "$OUT" -ef "$ROOT" ]; then
  echo "ERROR: Output directory resolved to repository root '$ROOT'." >&2
  exit 1
fi
cd "$ROOT"

echo "=== [0/6] Source manifest (pre-gate) & formalization.yaml schema check ==="
(cd "$ROOT" && find . -maxdepth 3 -not -path "./.lake*" -not -path "./.git*" -type f | LC_ALL=C sort | xargs "$SHASUM_BIN" -a 256) > "$OUT/source_sha256_before.txt"
/usr/bin/time -l "$UV_BIN" run --with pyyaml --with jsonschema python3 - "$ROOT/formalization.yaml" "$TRACK_DIR/docs/v0.4.schema.json" <<'PYEOF' 2>&1 | tee "$OUT/formalization_schema_check.log"
import json, pathlib, sys, yaml, jsonschema
doc = yaml.safe_load(pathlib.Path(sys.argv[1]).read_text())
schema = json.loads(pathlib.Path(sys.argv[2]).read_text())
jsonschema.validate(instance=doc, schema=schema)
print("PALOMAR_V04_SCHEMA_CHECK: PASS (formalization.yaml)")
PYEOF
echo "GATE_0_SCHEMA_AND_PREHASH: PASS" | tee -a "$OUT/summary.log"

echo "=== [1/6] Clean fresh build: lake --wfail build Solution TammesBV ==="
BUILD_DIR="$ROOT/.lake/build"
if [ -e "$BUILD_DIR" ] || [ -L "$BUILD_DIR" ]; then
  if [ -L "$BUILD_DIR" ] || [ ! -d "$BUILD_DIR" ] || [ "$(cd "$BUILD_DIR" && pwd -P)" != "$ROOT/.lake/build" ]; then
    echo "ERROR: Refusing unsafe build directory '$BUILD_DIR' (symlink or unexpected physical path)." >&2
    exit 1
  fi
  rm -rf "$BUILD_DIR"
fi
if [ -e "$BUILD_DIR" ] || [ -L "$BUILD_DIR" ]; then
  echo "ERROR: Failed to remove '$BUILD_DIR' before clean build." >&2
  exit 1
fi
/usr/bin/time -l "$LAKE_BIN" --wfail build Solution TammesBV 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_CLEAN_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/6] #print axioms gate ==="
/usr/bin/time -l "$LAKE_BIN" env "$LEAN_BIN" "$SCRIPT_DIR/CheckAxioms.lean" 2>&1 | tee "$OUT/axioms.log"
"$PYTHON3_BIN" - "$OUT/axioms.log" <<'PY'
import pathlib, re, sys
txt = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "TammesBV.tammes18_upper_bound_cos",
    "TammesBV.tammes18_upper_bound_deg",
    "TammesBV.tammes16_upper_bound_cos",
    "TammesBV.tammes16_upper_bound_deg",
}
found = {}
for line in txt.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
    if m:
        name = m.group(1)
        if name in found:
            raise SystemExit(f"AXIOM GATE FAIL: duplicate axiom record for {name}")
        found[name] = {x.strip() for x in m.group(2).split(",") if x.strip()}
if set(found.keys()) != expected:
    raise SystemExit(f"AXIOM GATE FAIL: expected {sorted(expected)}, got {sorted(found.keys())}")
for k, v in found.items():
    if v - allowed:
        raise SystemExit(f"AXIOM GATE FAIL: forbidden axioms for {k}: {sorted(v - allowed)}")
print("AXIOM GATE PASS:", {k: sorted(v) for k, v in sorted(found.items())})
PY
echo "GATE_2_AXIOMS: PASS" | tee -a "$OUT/summary.log"

echo "=== [4/6] Isolated Challenge compile + leanexport (Challenge & Solution) ==="
"$LAKE_BIN" env "$PYTHON3_BIN" - "$ROOT" "$OUT" "$TOOLCHAIN_DIR" <<'PY'
import os, pathlib, re, secrets, json, sys
root, out, prefix = map(pathlib.Path, sys.argv[1:4])
root = root.resolve()
cfg = json.loads((root / "comparator.json").read_text())
names = cfg["theorem_names"]
axs = cfg["permitted_axioms"]
t = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
s = t.split("def primitiveTargets", 1)[1].split("def builtinTargets", 1)[0]
prims = re.findall(r"^\s*``([A-Za-z0-9._]+),?\s*$", s, re.M)
if len(prims) < 24:
    raise SystemExit(f"Unexpected primitives count: {len(prims)}")
allnames = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *names, *axs, *prims]
(out / "targets.txt").write_text("\n".join(allnames) + "\n")
alias = "PalomarTammes" + secrets.token_hex(8)
(out / "alias.txt").write_text(alias + "\n")
local_cfg = dict(cfg)
local_cfg["challenge_module"] = alias + ".Challenge"
local_cfg.pop("enable_nanoda", None)
local_cfg["external_kernels"] = {}
(out / "local_comparator.json").write_text(json.dumps(local_cfg, indent=2) + "\n")
paths = [p for p in os.environ["LEAN_PATH"].split(":") if p and str(root / ".lake/build") not in p]
(out / "deps.path").write_text(":".join([str(prefix / "lib/lean"), *paths]) + "\n")
print(f"Prepared {len(allnames)} export targets; isolated Challenge alias={alias}")
PY

alias="$(cat "$OUT/alias.txt")"
targets=()
while IFS= read -r line; do targets+=("$line"); done < "$OUT/targets.txt"
mkdir -p "$OUT/$alias"

(
  export LEAN_PATH="$(cat "$OUT/deps.path")"
  "$LEAN_BIN" -o "$OUT/$alias/Challenge.olean" "$ROOT/Challenge.lean" 2>&1 | tee "$OUT/challenge_compile.log"
  export LEAN_PATH="$OUT:$LEAN_PATH"
  "$LEANEXPORT_BIN" "$alias.Challenge" -- "${targets[@]}" > "$OUT/challenge.ndjson"
)
/usr/bin/time -l "$LAKE_BIN" env "$LEANEXPORT_BIN" Solution -- "${targets[@]}" > "$OUT/solution.ndjson" 2> "$OUT/leanexport.time.log"
ls -lh "$OUT/challenge.ndjson" "$OUT/solution.ndjson"
echo "GATE_4_ISOLATED_CHALLENGE_AND_EXPORT: PASS" | tee -a "$OUT/summary.log"

"$PYTHON3_BIN" - "$OUT/nanoda.json" "$OUT/solution.ndjson" <<'PY'
import json, pathlib, sys
cfg = {
    "export_file_path": sys.argv[2],
    "use_stdin": False,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
    "pp_to_stdout": True,
    "print_axioms": True,
}
pathlib.Path(sys.argv[1]).write_text(json.dumps(cfg, indent=2) + "\n")
PY

"$PYTHON3_BIN" - "$OUT/solution.ndjson" "$ROOT" "$OUT/export_accounting.json" <<'ACCT_PY'
import json, pathlib, re, subprocess, sys
ndjson_path, root, out_path = map(pathlib.Path, sys.argv[1:4])
names = {0: ""}
decls = set()
kind_counts = {}
with ndjson_path.open() as f:
    for line in f:
        obj = json.loads(line)
        if "in" in obj:
            nid = obj["in"]
            if "str" in obj:
                p = obj["str"]["pre"]
                s = obj["str"]["str"]
                names[nid] = f"{names[p]}.{s}" if names[p] else s
            elif "num" in obj:
                p = obj["num"]["pre"]
                s = str(obj["num"]["i"])
                names[nid] = f"{names[p]}.{s}" if names[p] else s
            continue
        for k in ("axiom", "def", "thm", "opaque", "quot", "inductive"):
            if k in obj:
                kind_counts[k] = kind_counts.get(k, 0) + 1
                if k == "inductive":
                    ind = obj["inductive"]
                    kind_counts["constructors"] = kind_counts.get("constructors", 0) + len(ind.get("ctors", []))
                    kind_counts["recursors"] = kind_counts.get("recursors", 0) + len(ind.get("recs", []))
                    for t in ind.get("types", []):
                        decls.add(names.get(t["name"], ""))
                else:
                    decls.add(names.get(obj[k]["name"], ""))
                break
norm_decls = set()
for d in decls:
    norm_decls.add(d)
    m = re.match(r"^_private\.(?:[A-Za-z0-9_]+\.)+0\.(.+)$", d)
    if m:
        norm_decls.add(m.group(1))
src_thms = []
for lf in sorted((root / "TammesBV").glob("*.lean")):
    txt = lf.read_text()
    for m in re.finditer(r"^(?:private\s+)?(?:lemma|theorem)\s+([A-Za-z0-9_']+)", txt, re.M):
        src_thms.append(f"TammesBV.{m.group(1)}")
excluded = sorted(set(src_thms) - norm_decls)
try:
    mem_bytes = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip())
except Exception:
    mem_bytes = None
report = {
    "record_kinds": kind_counts,
    "con_ron_base_decls": sum(kind_counts.get(k, 0) for k in ("axiom", "def", "thm", "opaque", "inductive")),
    "nanoda_extra_items": kind_counts.get("constructors", 0) + kind_counts.get("recursors", 0) + kind_counts.get("quot", 0),
    "nanoda_total_checked": sum(kind_counts.get(k, 0) for k in ("axiom", "def", "thm", "opaque", "inductive", "constructors", "recursors", "quot")),
    "source_lemmas_total": len(set(src_thms)),
    "source_lemmas_excluded_from_export_count": len(excluded),
    "source_lemmas_excluded_from_export": excluded,
    "host_memsize_bytes": mem_bytes,
    "host_memsize_gib": round(mem_bytes / (1024**3), 2) if mem_bytes else None,
}
out_path.write_text(json.dumps(report, indent=2) + "\n")
ACCT_PY
echo "=== [3, 5, 6/6] Running independent read-only verification lanes in parallel (<= 3 cores) ==="
(
  /usr/bin/time -l "$CONRON_BIN" --verified --jobs=2 "$OUT/solution.ndjson" > "$OUT/con_ron.log" 2>&1
  "$PYTHON3_BIN" - "$OUT/con_ron.log" "$OUT/export_accounting.json" <<'CR_PY'
import json, pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
acct = json.loads(pathlib.Path(sys.argv[2]).read_text())
m = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$", log, re.M)
if not m or int(m.group(1)) != acct["con_ron_base_decls"] or int(m.group(1)) <= 0:
    raise SystemExit(f"CON-RON GATE FAIL: expected {acct['con_ron_base_decls']} accepted decls, match={m.group(0) if m else None}")
CR_PY
  echo "GATE_6A_CON_RON: PASS" >> "$OUT/summary.log"
) &
PID_CONRON=$!

(
  /usr/bin/time -l "$LAKE_BIN" env "$LEANCHECKER_BIN" --fresh -v Solution > "$OUT/leanchecker_fresh.log" 2>&1
  echo "GATE_3_LEANCHECKER_FRESH: PASS (exit 0)" | tee -a "$OUT/leanchecker_fresh.log" >> "$OUT/summary.log"

  /usr/bin/time -l "$NANODA_BIN" "$OUT/nanoda.json" > "$OUT/nanoda.log" 2>&1
  "$PYTHON3_BIN" - "$OUT/nanoda.log" "$OUT/export_accounting.json" <<'NA_PY'
import json, pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
acct = json.loads(pathlib.Path(sys.argv[2]).read_text())
m = re.search(r"^Checked (\d+) declarations with no errors$", log, re.M)
if not m or int(m.group(1)) != acct["nanoda_total_checked"] or int(m.group(1)) <= 0:
    raise SystemExit(f"NANODA GATE FAIL: expected {acct['nanoda_total_checked']} checked decls, match={m.group(0) if m else None}")
NA_PY
  echo "GATE_5_NANODA: PASS" >> "$OUT/summary.log"

  (
    cd "$OUT"
    unset LEAN_PATH
    /usr/bin/time -l "$LAKE_BIN" comparator --inadvisably-no-sandbox --config "$OUT/local_comparator.json" \
      --challenge-from-export "$OUT/challenge.ndjson" \
      --solution-from-export "$OUT/solution.ndjson" > "$OUT/comparator.log" 2>&1
  )
  echo "GATE_6B_COMPARATOR: PASS (exit 0)" | tee -a "$OUT/comparator.log" >> "$OUT/summary.log"
) &
PID_LANEA=$!

wait "$PID_LANEA"
wait "$PID_CONRON"
echo "=== ALL 6 MULTI-KERNEL VERIFICATION GATES PASSED ===" | tee -a "$OUT/summary.log"

echo "=== [Post-check] Source manifest (post-gate) immutability ==="
(cd "$ROOT" && find . -maxdepth 3 -not -path "./.lake*" -not -path "./.git*" -type f | LC_ALL=C sort | xargs "$SHASUM_BIN" -a 256) > "$OUT/source_sha256_after.txt"
diff -u "$OUT/source_sha256_before.txt" "$OUT/source_sha256_after.txt"
cp "$OUT/source_sha256_after.txt" "$OUT/source_sha256.txt"
echo "POST_CHECK_SOURCE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
