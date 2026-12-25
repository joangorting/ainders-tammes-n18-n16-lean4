# Machine-Checked Tammes Upper Bounds of 49.985° for 18 Points and 53.131° for 16 Points via Three-Point Semidefinite Programming in Lean 4

Self-contained Lean 4.36.0 + Mathlib formalization establishing two unconditional, zero-hypothesis machine-checked upper bounds for the Tammes spherical packing problem on S^2 via high-degree three-point Bachoc-Vallentin semidefinite programming:

- **Flagship N = 18 (`TammesBV.tammes18_upper_bound_cos`, `TammesBV.tammes18_upper_bound_deg`):** Every 18-point configuration on S^2 contains a distinct pair with inner product strictly greater than 643/1000 = 0.643, hence spherical distance strictly less than 49.985 deg < 50 deg (arccos(643/1000) ≈ 49.98411 deg). To our knowledge, as of December 24, 2026, this is the first publicly documented unconditional Lean 4 proof of a Tammes upper bound below 50 deg for 18 points.
- **Companion N = 16 (`TammesBV.tammes16_upper_bound_cos`, `TammesBV.tammes16_upper_bound_deg`):** Every 16-point configuration on S^2 contains a distinct pair with inner product strictly greater than 3/5 = 0.6, hence spherical distance strictly less than 53.131 deg (arccos(3/5) ≈ 53.13010 deg).

## Prior-Art Caveats

Unrefereed 2026 preprints report stronger exact-solution claims that are conditional or only partially formalized: Jacob Budnitz (December 20, 2026, `github.com/budnitzjacob-design/portfolio`, commit `d26f566e`) claims an exact N = 18 solution at approx. 49.556655 deg via a computer-assisted argument with partial Lean verification awaiting independent review, and Kamil Kępiński (October 12, 2026) and John Michael Uy (November 24, 2026) present conditional computer-assisted / five-hypothesis Lean claims for N = 16 at approx. 52.244396 deg. If independently confirmed unconditionally, those exact values are sharper than our three-point SDP bounds.

## Purity & Axioms

- Zero `sorry` in `Solution.lean` and all `TammesBV/*` modules (`Challenge.lean` contains only the target theorem statements).
- Zero `native_decide`, zero `Float`, zero custom axioms.
- Standard Lean/Mathlib axioms only: `[propext, Classical.choice, Quot.sound]`.

## Portable Build & Verification Commands

```bash
# Fetch prebuilt Mathlib oleans and build cleanly (Lean 4.36.0):
lake exe cache get
lake --wfail build Solution TammesBV

# Fresh Lean C++ kernel replay:
lake env leanchecker --fresh -v Solution

# Standalone exact-integer Kronecker certificate check directly from frozen Lean sources (+ 8/8 certificate tamper & 5/5 Lean-extraction controls):
python3 ../scripts/independent_verify_certs.py --from-lean .
```

On macOS with the companion scripts directory present (`../scripts/verify_4kernels.sh`, which uses `/usr/bin/time -l`, `LEAN_TOOLCHAIN_DIR` defaulting to `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0`, and `uv` via `UV_BIN` or `PATH` for Gate 0 schema validation), the full 6-gate multi-kernel verification can be run into any fresh nonexistent output directory:

```bash
bash ../scripts/verify_4kernels.sh ../verify_out
```

This checks `formalization.yaml` against `v0.4.schema.json`, builds `Solution` cleanly with `--wfail`, checks `#print axioms`, replays `Solution` through `leanchecker --fresh`, exports isolated `Challenge` and `Solution` `.ndjson` streams, verifies all four target theorems and their exported dependency closures independently through `nanoda_bin` and `con-ron --verified --jobs=2`, runs local `lake comparator` (invoked with `--inadvisably-no-sandbox` and `enable_nanoda` omitted because `nanoda_bin` and `con-ron` run directly on the identical exported `solution.ndjson`), and confirms pre/post source manifest immutability.

## Author, Citation & Attribution

See `AUTHORS.md`, `CITATION.cff`, and `LICENSE` (MIT).

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
