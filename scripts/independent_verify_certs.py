#!/usr/bin/env python3
"""Independent read-only exact-integer verifier for Tammes 3-point BV certificates.
Zero code shared with certificate synthesis. Performs deterministic exact-integer
verification of Checks 1-5 (full grid / full Kronecker multi-slice identities)
plus 4 adversarial tamper negative controls per certificate (8/8 total) and 9 Lean-extraction negative controls.
"""
import copy
import json
import sys
import ast
import hashlib
import re
import time
from pathlib import Path
from fractions import Fraction


def chebT_int(x: int, k: int) -> int:
    if k == 0:
        return 1
    if k == 1:
        return x
    a, b = 1, x
    for _ in range(2, k + 1):
        a, b = b, 2 * x * b - a
    return b


def eval_list_int(vs, x: int) -> int:
    return sum(c * chebT_int(x, i) for i, c in enumerate(vs))


def Qk_int(k: int, u: int, v: int, t: int) -> int:
    if k == 0:
        return 1
    z = t - u * v
    w = (1 - u * u) * (1 - v * v)
    if k == 1:
        return z
    q0, q1 = 1, z
    for _ in range(1, k):
        q0, q1 = q1, 2 * z * q1 - w * q0
    return q1


def sym_three_poly_int(F_int, u: int, v: int, t: int) -> int:
    tot = 0
    for k, wt, vs in F_int:
        fu, fv, ft = eval_list_int(vs, u), eval_list_int(vs, v), eval_list_int(vs, t)
        s = (
            fu * fv * Qk_int(k, u, v, t)
            + fv * ft * Qk_int(k, v, t, u)
            + ft * fu * Qk_int(k, t, u, v)
        )
        tot += wt * s
    return tot


def two_equal_poly_int(F_int, w: int) -> int:
    tot = 0
    for k, wt, vs in F_int:
        fw = eval_list_int(vs, w)
        if k == 0:
            tot += wt * (fw * fw + 2 * sum(vs) * fw)
        else:
            tot += wt * (((1 - w * w) ** k) * (fw * fw))
    return tot


def diag_poly_int(F_int) -> int:
    tot = 0
    for k, wt, vs in F_int:
        if k == 0:
            s = sum(vs)
            tot += wt * s * s
    return tot


def ev1_int(p, x: int) -> int:
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def ev1_hom_int(num: int, den: int, deg: int, p) -> int:
    tot = 0
    for i, c in enumerate(p):
        tot += c * (num ** i) * (den ** (deg - i))
    return tot


def ev3_int(p, x: int, y: int, z: int) -> int:
    acc_z = 0
    for sl in reversed(p):
        acc_y = 0
        for row in reversed(sl):
            acc_y = acc_y * y + ev1_int(row, x)
        acc_z = acc_z * z + acc_y
    return acc_z


def mlen2(p) -> int:
    return max((len(r) for r in p), default=0)


def mlen3(p) -> int:
    return max((mlen2(s) for s in p), default=0)


def mlenY3(p) -> int:
    return max((len(s) for s in p), default=0)


def norm1_int(p) -> int:
    return sum(abs(c) for c in p)


def norm3_int(p) -> int:
    return sum(abs(c) for sl in p for row in sl for c in row)


def norm3_at_int(M: int, p) -> int:
    tot = 0
    mp = 1
    for sl in p:
        tot += mp * sum(abs(c) for row in sl for c in row)
        mp *= M
    return tot


def ebox_eval_int(d: int, Bx: int, By: int, Bz: int, p) -> int:
    e1v = 1 + 7 * Bx
    e2v = 1 + 9 * By
    e3v = 1 + 5 * Bz
    tot = 0
    e3p = 1
    for c, sl in enumerate(p):
        e2p = 1
        for b, row in enumerate(sl):
            e1p = 1
            for a, coeff in enumerate(row):
                if coeff:
                    tot += coeff * (1 << (3 * d - 2 * a - 3 * b - 3 * c)) * e1p * e2p * e3p
                e1p *= e1v
            e2p *= e2v
        e3p *= e3v
    return tot


def ebox_norm_int(d: int, M: int, p) -> int:
    tot = 0
    e3p = 1
    for c, sl in enumerate(p):
        e2p = 1
        for b, row in enumerate(sl):
            e1p = 1
            for a, coeff in enumerate(row):
                if coeff:
                    tot += abs(coeff) * (1 << (3 * d - 2 * a - 3 * b - 3 * c)) * e1p * e2p * e3p
                e1p *= 8
            e2p *= 10
        e3p *= (1 + 5 * M)
    return tot


def weights_and_irreps(cN: int, cD: int, Bx: int, By: int, Bz: int):
    E1 = 1 + 7 * Bx
    E2 = 1 + 9 * By
    E3 = 1 + 5 * Bz
    W0 = 512 * (cD ** 3)
    W1 = 32 * (cD ** 2) * (48 * cN + 4 * (cN - cD) * E1 - cD * E1 * E1 + 4 * cD * E2)
    W2 = 8 * cD * (
        192 * cN * cN + 32 * cN * (cN - cD) * E1 - 8 * cN * cD * E1 * E1
        + (32 * cN * cD + 8 * (cN - cD) ** 2) * E2 - 2 * cD * (cN - cD) * E1 * E2
        + 24 * cD * (cN - cD) * E3 + cD * cD * E2 * E2 - 4 * cD * cD * E1 * E3
    )
    W3 = 8 * (8 + 2 * E1 + E2 + E3) * (8 * cN ** 3 - 2 * cN * cN * cD * E1 + cN * cD * cD * E2 - (cD ** 3) * E3)
    W4 = 32 * (cD ** 3) * (16 + 4 * E3 - E1 * E1 + 4 * E2)
    e1sq = E1 * E1
    e2sq = E2 * E2
    D2 = e1sq * e2sq - 8 * e2sq * E2 - 8 * e1sq * E1 * E3 - 432 * E3 * E3 + 72 * E1 * E2 * E3
    G11 = 128 * e1sq - 768 * E2
    G12 = 1152 * E3 - 32 * E1 * E2
    G22 = 32 * e2sq - 192 * E1 * E3
    return [W0, W1, W2, W3, W4], D2, G11, G12, G22


def eval_sos_int(cN: int, cD: int, sos_tri, Bx: int, By: int, Bz: int) -> int:
    Warr, D2, G11, G12, G22 = weights_and_irreps(cN, cD, Bx, By, Bz)
    acc = 0
    for wIdx, et, p, q in sos_tri:
        w = Warr[wIdx] if 0 <= wIdx < 5 else 0
        if et == 1:
            pv = ev3_int(p, Bx, By, Bz)
            acc += w * (1024 * pv * pv)
        elif et == 2:
            pv = ev3_int(p, Bx, By, Bz)
            acc += w * (D2 * pv * pv)
        elif et == 3:
            pv = ev3_int(p, Bx, By, Bz)
            qv = ev3_int(q, Bx, By, Bz)
            acc += w * (G11 * pv * pv + 2 * G12 * pv * qv + G22 * qv * qv)
        else:
            raise ValueError(f"Invalid eType {et}")
    return acc




def sos_max_x_len_int(sos_tri) -> int:
    """Upper bound on x-length of sosPoly (matching sosLC in CertCheck.lean)."""
    # Weights W_0..W_4 have x-lengths <= 1, 3, 3, 3, 3; Delta2 has x-len 5; G11/12/22 have x-len <= 3.
    w_xlen = [1, 3, 3, 3, 3]
    best = 0
    for wIdx, et, p, q in sos_tri:
        wx = w_xlen[wIdx] if 0 <= wIdx < 5 else 0
        if et == 1:
            px = mlen3(p)
            best = max(best, wx + 2 * px)
        elif et == 2:
            px = mlen3(p)
            best = max(best, wx + 5 + 2 * px)
        elif et == 3:
            px, qx = mlen3(p), mlen3(q)
            best = max(best, wx + 3 + 2 * max(px, qx))
    return best


def sos_max_z_len_int(sos_tri) -> int:
    """Upper bound on z-length of sosPoly (matching sosLenC in CertCheck.lean)."""
    # Weights W_0..W_4 have z-lengths <= 1, 1, 2, 3, 2; Delta2 has z-len 3; G11/12/22 have z-len <= 2.
    w_zlen = [1, 1, 2, 3, 2]
    best = 0
    for wIdx, et, p, q in sos_tri:
        wz = w_zlen[wIdx] if 0 <= wIdx < 5 else 0
        if et == 1:
            pz = len(p)
            best = max(best, wz + 2 * pz)
        elif et == 2:
            pz = len(p)
            best = max(best, wz + 3 + 2 * pz)
        elif et == 3:
            pz, qz = len(p), len(q)
            best = max(best, wz + 2 + 2 * max(pz, qz))
    return best


def sos_norm_bound_int(cN: int, cD: int, M: int, sos_tri) -> int:
    """Upper bound on the 1-norm of sosPoly evaluated at |Z| <= M (matching sosNC in CertCheck.lean)."""
    nE1 = 8
    nE2 = 10
    nE3 = 1 + 5 * M
    nW0 = 512 * (cD ** 3)
    nW1 = 32 * (cD ** 2) * (48 * abs(cN) + 4 * abs(cN - cD) * nE1 + abs(cD) * nE1 * nE1 + 4 * abs(cD) * nE2)
    nW2 = 8 * abs(cD) * (
        192 * cN * cN + 32 * abs(cN * (cN - cD)) * nE1 + 8 * abs(cN * cD) * nE1 * nE1
        + abs(32 * cN * cD + 8 * (cN - cD) ** 2) * nE2 + 2 * abs(cD * (cN - cD)) * nE1 * nE2
        + 24 * abs(cD * (cN - cD)) * nE3 + (cD * cD) * nE2 * nE2 + 4 * (cD * cD) * nE1 * nE3
    )
    nW3 = 8 * (8 + 2 * nE1 + nE2 + nE3) * (
        8 * abs(cN ** 3) + 2 * abs(cN * cN * cD) * nE1 + abs(cN * cD * cD) * nE2 + abs(cD ** 3) * nE3
    )
    nW4 = 32 * (cD ** 3) * (16 + 4 * nE3 + nE1 * nE1 + 4 * nE2)
    nWarr = [nW0, nW1, nW2, nW3, nW4]
    nD2 = (nE1 ** 2) * (nE2 ** 2) + 8 * (nE2 ** 3) + 8 * (nE1 ** 3) * nE3 + 432 * (nE3 ** 2) + 72 * nE1 * nE2 * nE3
    nG11 = 128 * (nE1 ** 2) + 768 * nE2
    nG12 = 1152 * nE3 + 32 * nE1 * nE2
    nG22 = 32 * (nE2 ** 2) + 192 * nE1 * nE3
    tot = 0
    for wIdx, et, p, q in sos_tri:
        nw = nWarr[wIdx] if 0 <= wIdx < 5 else 0
        if et == 1:
            np = norm3_at_int(M, p)
            tot += nw * (1024 * np * np)
        elif et == 2:
            np = norm3_at_int(M, p)
            tot += nw * (nD2 * np * np)
        elif et == 3:
            np = norm3_at_int(M, p)
            nq = norm3_at_int(M, q)
            tot += nw * (nG11 * np * np + 2 * nG12 * np * nq + nG22 * nq * nq)
    return tot



def _is_strict_int(x) -> bool:
    return type(x) is int


def _validate_poly1(obj, name: str) -> str | None:
    if not isinstance(obj, list):
        return f"{name} must be a list"
    for v in obj:
        if not _is_strict_int(v):
            return f"{name} contains non-int value {type(v).__name__}"
    return None


def _validate_poly3(obj, name: str) -> str | None:
    if not isinstance(obj, list):
        return f"{name} must be a 3D list"
    for sl in obj:
        if not isinstance(sl, list):
            return f"{name} slice must be a list"
        for row in sl:
            if not isinstance(row, list):
                return f"{name} row must be a list"
            for v in row:
                if not _is_strict_int(v):
                    return f"{name} contains non-int value {type(v).__name__}"
    return None


def validate_cert_schema(cert: dict) -> str | None:
    if not isinstance(cert, dict):
        return "Certificate must be a dict"
    int_fields = ["N", "d", "cN", "cD", "DF", "S_tri", "S_uni", "g_tri", "kB_box", "n_box", "kB_tri", "n_tri"]
    for k in int_fields:
        if k not in cert or not _is_strict_int(cert[k]):
            return f"Field {k} must be a strict int"
    if not isinstance(cert.get("F_int"), list):
        return "F_int must be a list"
    for idx, item in enumerate(cert["F_int"]):
        if not isinstance(item, (list, tuple)) or len(item) != 3:
            return f"F_int[{idx}] must be a 3-tuple"
        k, wt, vs = item
        if not (_is_strict_int(k) and _is_strict_int(wt)) or k < 0:
            return f"F_int[{idx}] has invalid (k, wt) types"
        err = _validate_poly1(vs, f"F_int[{idx}].vs")
        if err:
            return err
    for name in ("Phi3_e", "Phi3_xyz", "R_tri"):
        err = _validate_poly3(cert.get(name), name)
        if err:
            return err
    if not isinstance(cert.get("sos_tri"), list):
        return "sos_tri must be a list"
    for idx, term in enumerate(cert["sos_tri"]):
        if not isinstance(term, (list, tuple)) or len(term) != 4:
            return f"sos_tri[{idx}] must be a 4-tuple"
        wt_i, et_i, p3, q3 = term
        if not (_is_strict_int(wt_i) and _is_strict_int(et_i)):
            return f"sos_tri[{idx}] has non-int (w, e)"
        if wt_i not in (0, 1, 2, 3, 4) or et_i not in (1, 2, 3):
            return f"sos_tri[{idx}] has out-of-range (w={wt_i}, e={et_i})"
        err = _validate_poly3(p3, f"sos_tri[{idx}].p")
        if err:
            return err
        err = _validate_poly3(q3, f"sos_tri[{idx}].q")
        if err:
            return err
    for name in ("Y1_uni", "Y2_uni"):
        lst = cert.get(name)
        if not isinstance(lst, list):
            return f"{name} must be a list"
        for idx, poly in enumerate(lst):
            err = _validate_poly1(poly, f"{name}[{idx}]")
            if err:
                return err
    err = _validate_poly1(cert.get("R_uni"), "R_uni")
    if err:
        return err
    return None


_LEAN_REGION_TOK_RE = re.compile(
    r"\s*(?:(:=|\.flatten|\[|\]|\(|\)|⟨|⟩|\{|\}|,|:|×)|(-?(?:0|[1-9][0-9]*))|([A-Za-z_ℕℤ][A-Za-z0-9_ℕℤ]*))"
)


def _tokenize_lean_region(region: str, source_label: str) -> list[tuple[str, object]]:
    """Tokenize the entire Lean declaration region with 100% consumption.
    Rejects comments (`--`, `/-`, `-/`), `#check`, floats, booleans, underscores in numbers,
    leading `+`, and any unsupported character or token.
    """
    if "--" in region or "/-" in region or "-/" in region:
        raise ValueError(f"Lean comment or consecutive-minus token rejected in declaration region ({source_label})")
    tokens: list[tuple[str, object]] = []
    pos = 0
    n = len(region)
    while pos < n:
        if region[pos].isspace():
            pos += 1
            continue
        m = _LEAN_REGION_TOK_RE.match(region, pos)
        if not m:
            raise ValueError(f"Unsupported Lean token at offset {pos} in {source_label}: {region[pos:pos+32]!r}")
        pos = m.end()
        if m.group(1) is not None:
            tokens.append(("P", m.group(1)))
        elif m.group(2) is not None:
            if pos < n and not (region[pos].isspace() or region[pos] in "[]()⟨⟩{},"):
                raise ValueError(f"Invalid trailing character after integer literal in {source_label}: {region[m.start(2):pos+16]!r}")
            tokens.append(("I", int(m.group(2))))
        else:
            tok_id = m.group(3)
            if tok_id in ("True", "False", "true", "false"):
                raise ValueError(f"Unsupported boolean literal {tok_id!r} in {source_label}")
            tokens.append(("ID", tok_id))
    return tokens


def extract_cert_from_lean_text(text: str, prefix: str, source_label: str = "<memory>") -> dict:
    """Closed-grammar, total-consumption extractor for TammesBV/CertXXData.lean.
    1. Validates the file header before `namespace TammesBV` and trailer after `end TammesBV`.
    2. Tokenizes the entire declaration region with zero comments and zero skipped characters.
    3. Parses EVERY declaration against the exact closed grammar of the 7 allowed Lean types.
    4. Validates declared Lean types on every referenced symbol and forbids unused definitions.
    """
    m_ns = re.search(r"^namespace TammesBV\s*$", text, re.M)
    if not m_ns:
        raise ValueError(f"Missing 'namespace TammesBV' in {source_label}")
    m_end = re.search(r"^end TammesBV\s*$", text[m_ns.end():], re.M)
    if not m_end:
        raise ValueError(f"Missing 'end TammesBV' in {source_label}")

    header = text[:m_ns.start()].strip()
    # Allow at most one leading license block comment before `module`
    if header.startswith("/-"):
        end_hdr_c = header.find("-/")
        if end_hdr_c < 0:
            raise ValueError(f"Unclosed header comment in {source_label}")
        header = header[end_hdr_c + 2:].strip()
    if "--" in header or "/-" in header or "-/" in header:
        raise ValueError(f"Unexpected comment in file header ({source_label})")
    allowed_hdr_re = re.compile(
        r"^(?:module|public import TammesBV\.CertCheck|set_option maxRecDepth \d+|set_option maxHeartbeats \d+|@\[expose\] public section)$"
    )
    for hline in header.splitlines():
        hl = hline.strip()
        if hl and not allowed_hdr_re.fullmatch(hl):
            raise ValueError(f"Unsupported header statement in {source_label}: {hl!r}")

    after_end = text[m_ns.end() + m_end.end():].strip()
    if after_end not in ("", "end"):
        raise ValueError(f"Unexpected trailing content after 'end TammesBV' in {source_label}: {after_end[:60]!r}")

    region = text[m_ns.end():m_ns.end() + m_end.start()]
    tokens = _tokenize_lean_region(region, source_label)
    ntok = len(tokens)
    idx = 0

    def peek(offset: int = 0):
        j = idx + offset
        return tokens[j] if j < ntok else None

    def expect(kind: str, val=None):
        nonlocal idx
        if idx >= ntok:
            raise ValueError(f"Unexpected EOF in {source_label}, expected ({kind}, {val!r})")
        tk, tv = tokens[idx]
        if tk != kind or (val is not None and tv != val):
            raise ValueError(f"Expected ({kind}, {val!r}), got {tokens[idx]!r} in {source_label}")
        idx += 1
        return tv

    def parse_int() -> int:
        return expect("I")

    def parse_bracket_list(elem_fn):
        expect("P", "[")
        items = []
        if peek() == ("P", "]"):
            expect("P", "]")
            return items
        while True:
            items.append(elem_fn())
            if peek() == ("P", ","):
                expect("P", ",")
                continue
            expect("P", "]")
            return items

    def parse_poly1():
        return parse_bracket_list(parse_int)

    def parse_poly2():
        return parse_bracket_list(parse_poly1)

    def parse_poly3():
        return parse_bracket_list(parse_poly2)

    def parse_f_tuple():
        expect("P", "(")
        k = parse_int()
        expect("P", ",")
        wt = parse_int()
        expect("P", ",")
        vs = parse_poly1()
        expect("P", ")")
        return [k, wt, vs]

    def parse_sos_term():
        expect("P", "⟨")
        w = parse_int()
        expect("P", ",")
        e = parse_int()
        expect("P", ",")
        p3 = parse_poly3()
        expect("P", ",")
        q3 = parse_poly3()
        expect("P", "⟩")
        return [w, e, p3, q3]

    def parse_ident_list():
        return parse_bracket_list(lambda: expect("ID"))

    def parse_type_expr() -> str:
        # Closed grammar of the 7 permitted Lean types
        t = peek()
        if t == ("ID", "P1"):
            expect("ID", "P1")
            return "P1"
        if t == ("ID", "P3"):
            expect("ID", "P3")
            return "P3"
        if t == ("ID", "BVIntCert"):
            expect("ID", "BVIntCert")
            return "BVIntCert"
        if t == ("ID", "List"):
            expect("ID", "List")
            t2 = peek()
            if t2 == ("ID", "P1"):
                expect("ID", "P1")
                return "List P1"
            if t2 == ("ID", "SosTerm3"):
                expect("ID", "SosTerm3")
                return "List SosTerm3"
            if t2 == ("P", "("):
                expect("P", "(")
                t3 = peek()
                if t3 == ("ID", "List"):
                    expect("ID", "List")
                    expect("ID", "SosTerm3")
                    expect("P", ")")
                    return "List (List SosTerm3)"
                if t3 == ("ID", "ℕ"):
                    expect("ID", "ℕ")
                    expect("P", "×")
                    expect("ID", "ℤ")
                    expect("P", "×")
                    expect("ID", "List")
                    expect("ID", "ℤ")
                    expect("P", ")")
                    return "List (ℕ × ℤ × List ℤ)"
        raise ValueError(f"Unsupported declared Lean type starting at {t!r} in {source_label}")

    def parse_bv_struct() -> dict[str, tuple[str, object]]:
        expect("P", "{")
        fields: dict[str, tuple[str, object]] = {}
        while True:
            fname = expect("ID")
            if fname in fields:
                raise ValueError(f"Duplicate struct field {fname!r} in {source_label}")
            expect("P", ":=")
            nxt = peek()
            if nxt is not None and nxt[0] == "I":
                fields[fname] = ("I", expect("I"))
            elif nxt is not None and nxt[0] == "ID":
                fields[fname] = ("ID", expect("ID"))
            else:
                raise ValueError(f"Invalid struct field value for {fname!r}: {nxt!r} in {source_label}")
            if peek() == ("P", ","):
                expect("P", ",")
                continue
            expect("P", "}")
            return fields

    defs: dict[str, tuple[str, str, object]] = {}
    while idx < ntok:
        expect("ID", "def")
        dname = expect("ID")
        if dname in defs:
            raise ValueError(f"Duplicate definition {dname!r} in {source_label}")
        expect("P", ":")
        dtype = parse_type_expr()
        expect("P", ":=")

        if dtype == "List (ℕ × ℤ × List ℤ)":
            # Either a chunk literal [(k, wt, [...]), ...] OR [id0, id1, ...].flatten
            if peek() == ("P", "[") and peek(1) is not None and peek(1)[0] == "ID":
                refs = parse_ident_list()
                expect("P", ".flatten")
                defs[dname] = (dtype, "flatten_refs", refs)
            else:
                val = parse_bracket_list(parse_f_tuple)
                defs[dname] = (dtype, "val", val)
        elif dtype == "P3":
            defs[dname] = (dtype, "val", parse_poly3())
        elif dtype == "List P1":
            defs[dname] = (dtype, "val", parse_poly2())
        elif dtype == "P1":
            defs[dname] = (dtype, "val", parse_poly1())
        elif dtype == "List SosTerm3":
            defs[dname] = (dtype, "val", parse_bracket_list(parse_sos_term))
        elif dtype == "List (List SosTerm3)":
            # Must be an identifier list of `List SosTerm3` chunks — NO `.flatten` permitted!
            refs = parse_ident_list()
            defs[dname] = (dtype, "chunk_refs", refs)
        elif dtype == "BVIntCert":
            defs[dname] = (dtype, "struct", parse_bv_struct())
        else:
            raise ValueError(f"Unhandled type {dtype!r}")

    if prefix not in defs or defs[prefix][0] != "BVIntCert":
        raise ValueError(f"Missing BVIntCert definition '{prefix}' in {source_label}")

    used_defs: set[str] = {prefix}
    fields = defs[prefix][2]
    expected_int_fields = {
        "N", "d", "cN", "cD", "DF", "S_tri", "S_uni", "g_tri",
        "kB_box", "n_box", "kB_tri", "n_tri",
    }
    expected_ref_types = {
        "F_int": "List (ℕ × ℤ × List ℤ)",
        "Phi3_e": "P3",
        "Phi3_xyz": "P3",
        "sos_tri": "List (List SosTerm3)",
        "R_tri": "P3",
        "Y1_uni": "List P1",
        "Y2_uni": "List P1",
        "R_uni": "P1",
    }
    all_expected = expected_int_fields | set(expected_ref_types.keys())
    if set(fields.keys()) != all_expected:
        raise ValueError(f"Struct field mismatch in '{prefix}': extra={set(fields) - all_expected}, missing={all_expected - set(fields)}")

    cert: dict[str, object] = {}
    for k in expected_int_fields:
        fk, fv = fields[k]
        if fk != "I" or type(fv) is not int:
            raise ValueError(f"Field {k} must be an integer literal in {source_label}")
        cert[k] = fv

    for k, req_ty in expected_ref_types.items():
        fk, ref_name = fields[k]
        if fk != "ID" or ref_name not in defs:
            raise ValueError(f"Field {k} must reference a defined symbol in {source_label}")
        used_defs.add(ref_name)
        dty, dkind, dval = defs[ref_name]
        if dty != req_ty:
            raise ValueError(f"Type mismatch for {k} -> {ref_name}: expected {req_ty!r}, got {dty!r}")
        if dkind == "val":
            cert[k] = dval
        elif dkind == "flatten_refs":
            out = []
            for r in dval:
                if r not in defs:
                    raise ValueError(f"Undefined chunk '{r}' in {ref_name} ({source_label})")
                used_defs.add(r)
                rty, rkind, rval = defs[r]
                if rty != req_ty or rkind != "val":
                    raise ValueError(f"Invalid chunk '{r}' in {ref_name}: expected {req_ty!r} literal")
                out.extend(rval)
            cert[k] = out
        elif dkind == "chunk_refs":
            out = []
            for r in dval:
                if r not in defs:
                    raise ValueError(f"Undefined SOS chunk '{r}' in {ref_name} ({source_label})")
                used_defs.add(r)
                rty, rkind, rval = defs[r]
                if rty != "List SosTerm3" or rkind != "val":
                    raise ValueError(f"Invalid SOS chunk '{r}' in {ref_name}: expected 'List SosTerm3' literal")
                out.extend(rval)
            cert[k] = out
        else:
            raise ValueError(f"Unexpected def kind {dkind!r} for {ref_name}")

    unused = sorted(set(defs.keys()) - used_defs)
    if unused:
        raise ValueError(f"Unused/unexpected definitions in {source_label}: {unused[:5]}")

    schema_err = validate_cert_schema(cert)
    if schema_err is not None:
        raise ValueError(f"Extracted certificate failed strict schema check ({source_label}): {schema_err}")
    return cert


def extract_cert_from_lean(lean_path: Path, prefix: str) -> dict:
    return extract_cert_from_lean_text(lean_path.read_text(encoding="utf-8"), prefix, str(lean_path))


def run_extraction_negative_controls(lean_path: Path, prefix: str):
    """Verify closed-grammar Lean extractor rejects all 9 adversarial source mutations."""
    orig = lean_path.read_text(encoding="utf-8")

    def expect_reject(label: str, mutated: str) -> str:
        try:
            extract_cert_from_lean_text(mutated, prefix, f"{lean_path.name}:{label}")
        except ValueError as e:
            return str(e)
        raise RuntimeError(f"EXTRACTION CONTROL {label} FAILED: mutation was accepted")

    # E1: fractional literal inside F_int
    m_f = re.search(r"(def\s+" + re.escape(prefix) + r"F_0\s*:[^=]+:=\s*\[\s*\(\s*\d+\s*,\s*\d+\s*,\s*\[)(-?\d+)", orig)
    if not m_f:
        raise RuntimeError("Could not locate F_0 literal for E1")
    m1 = expect_reject("E1_frac", orig[:m_f.start(2)] + m_f.group(2) + ".25" + orig[m_f.end(2):])

    # E2: boolean literal in N
    bad_bool = re.sub(r"\{\s*N\s*:=\s*\d+", "{ N := True", orig, count=1)
    if bad_bool == orig:
        raise RuntimeError("Could not inject E2")
    m2 = expect_reject("E2_bool", bad_bool)

    # E3: unsupported Lean method expression (.take 0)
    bad_expr = re.sub(r"(def\s+" + re.escape(prefix) + r"F\s*:[^=]+:=\s*)(\[[^\]]+\]\.flatten)", r"\1(\2).take 0", orig, count=1)
    if bad_expr == orig:
        raise RuntimeError("Could not inject E3")
    m3 = expect_reject("E3_take0", bad_expr)

    # E4: Lean line-comment / Python double-negation mutation (--4392477,\n)
    m_c = re.search(r"(-11326117,)(\d+,)", orig)
    if not m_c:
        raise RuntimeError("Could not inject E4")
    m4 = expect_reject("E4_comment", orig[:m_c.start(2)] + "--" + m_c.group(2) + "\n    " + orig[m_c.end(2):])

    # E5: block-commented original def containing `end TammesBV` + active `abbrev` replacement
    m_d = re.search(r"(def\s+" + re.escape(prefix) + r"F_0\s*:[^\n]+:=\s*\[.*?\n\])", orig, re.DOTALL)
    if not m_d:
        raise RuntimeError("Could not inject E5")
    bad_blk = (
        orig[:m_d.start(1)]
        + "/-\n" + m_d.group(1) + "\nend TammesBV\n-/\nabbrev " + prefix + "F_0 : List (ℕ × ℤ × List ℤ) := []"
        + orig[m_d.end(1):]
    )
    m5 = expect_reject("E5_block_comment", bad_blk)

    # E6: extra definition + indented abbrev before `end TammesBV`
    m_end = re.search(r"^end TammesBV\s*$", orig, re.M)
    if not m_end:
        raise RuntimeError("Could not locate end TammesBV for E6/E7")
    m6 = expect_reject("E6_indented_abbrev", orig[:m_end.start()] + "def extra : P1 := [0]\n  abbrev extra2 : P1 := [1]\n\n" + orig[m_end.start():])

    # E7: extra definition + `#check` command before `end TammesBV`
    m7 = expect_reject("E7_hash_check", orig[:m_end.start()] + "def extra : P1 := [0]\n#check " + prefix + "\n\n" + orig[m_end.start():])

    # E8: altered declared type on cert16F_0 (changed to `ℕ`)
    bad_ty = re.sub(r"^(def\s+" + re.escape(prefix) + r"F_0\s*:\s*)List \(ℕ × ℤ × List ℤ\)", r"\1ℕ", orig, count=1, flags=re.M)
    if bad_ty == orig:
        raise RuntimeError("Could not inject E8")
    m8 = expect_reject("E8_wrong_type", bad_ty)

    # E9: `.flatten` appended to `List (List SosTerm3)` definition
    bad_sos_flat = re.sub(r"^(def\s+" + re.escape(prefix) + r"Sos\s*:\s*List \(List SosTerm3\)\s*:=\s*\[[^\]]+\])", r"\1.flatten", orig, count=1, flags=re.M)
    if bad_sos_flat == orig:
        raise RuntimeError("Could not inject E9")
    m9 = expect_reject("E9_sos_flatten", bad_sos_flat)

    print(f"  [EXTRACTION NEG CONTROLS {lean_path.name}:{prefix}] 9/9 REJECTED as expected ({m1}; {m2}; {m3}; {m4}; {m5}; {m6}; {m7}; {m8}; {m9})")


def cert_canonical_sha256(cert: dict) -> str:
    payload = json.dumps(cert, separators=(",", ":"), sort_keys=True).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def verify_cert(cert: dict) -> tuple[bool, str]:
    t0 = time.time()
    schema_err = validate_cert_schema(cert)
    if schema_err is not None:
        return False, f"Schema/type validation failed: {schema_err}"
    N, d, cN, cD, DF = cert["N"], cert["d"], cert["cN"], cert["cD"], cert["DF"]
    S_tri, S_uni, g_tri = cert["S_tri"], cert["S_uni"], cert["g_tri"]
    kB_box, n_box = cert["kB_box"], cert["n_box"]
    kB_tri, n_tri = cert["kB_tri"], cert["n_tri"]
    F_int = cert["F_int"]
    Phi3_e = cert["Phi3_e"]
    Phi3_xyz = cert["Phi3_xyz"]
    sos_tri = cert["sos_tri"]
    R_tri = cert["R_tri"]
    Y1_uni, Y2_uni, R_uni = cert["Y1_uni"], cert["Y2_uni"], cert["R_uni"]

    # Metadata & domain checks
    cPhi_raw = 524288 * (cD ** 3) * (S_tri ** 2)
    cSOS_raw = 3 * (DF ** 3) * (8 ** d)
    if not (N >= 2 and d >= 1 and cD > 0 and cD <= 2 * cN and 1000 * cN <= 645 * cD):
        return False, "Domain sanity failed"
    if not (DF > 0 and S_tri > 0 and S_uni > 0 and g_tri > 0):
        return False, "Scale sanity failed"
    if cPhi_raw % g_tri != 0 or cSOS_raw % g_tri != 0:
        return False, "g_tri divisibility failed"
    cPhi = cPhi_raw // g_tri
    cSOS = cSOS_raw // g_tri
    for k, wt, vs in F_int:
        if wt < 0 or k > d or k + len(vs) > d + 1:
            return False, f"Factor invalid: k={k}, wt={wt}, len={len(vs)}"

    # Total degree check on Phi3_e
    for c_i, sl in enumerate(Phi3_e):
        for b_i, row in enumerate(sl):
            for a_i, coeff in enumerate(row):
                if coeff != 0 and a_i + b_i + c_i > d:
                    return False, f"Phi3_e degree overflow at ({a_i},{b_i},{c_i})"

    # Check 1: full integer grid on ALL ordered triples u <= v <= t in [-d//2 .. d - d//2]
    m = d // 2
    grid = list(range(-m, d + 1 - m))
    n_triples = 0
    for u in grid:
        for v in grid:
            if u > v:
                continue
            for t in grid:
                if v > t:
                    continue
                n_triples += 1
                lhs = sym_three_poly_int(F_int, u, v, t)
                rhs = ev3_int(Phi3_e, u + v + t, u * v + v * t + t * u, u * v * t)
                if lhs != rhs:
                    return False, f"Check 1 failed at ({u},{v},{t}): diff={lhs - rhs}"

    # Check 2: exact deterministic multi-slice Kronecker check for Phi3_e -> Phi3_xyz
    M_box = (mlen3(Phi3_e) + mlenY3(Phi3_e) + 2 * len(Phi3_e) + 3 + len(Phi3_xyz)) // 2 + 1
    B_box = 1 << kB_box
    Bn_box = B_box ** n_box
    if ebox_norm_int(d, M_box, Phi3_e) + norm3_at_int(M_box, Phi3_xyz) >= B_box:
        return False, "Check 2 Kronecker norm bound failed"
    if 2 * mlen3(Phi3_e) + mlenY3(Phi3_e) + len(Phi3_e) + 3 > n_box or mlen3(Phi3_xyz) > n_box:
        return False, "Check 2 Kronecker stride bound failed"
    for z in range(-M_box, M_box + 1):
        if ebox_eval_int(d, B_box, Bn_box, z, Phi3_e) != ev3_int(Phi3_xyz, B_box, Bn_box, z):
            return False, f"Check 2 Kronecker slice failed at z={z}"

    # Check 3: exact deterministic multi-slice Kronecker check for 3-point SOS identity
    sos_zlen = sos_max_z_len_int(sos_tri)
    sos_xlen = sos_max_x_len_int(sos_tri)
    M_tri = max(len(Phi3_xyz), sos_zlen, len(R_tri)) // 2 + 1
    B_tri = 1 << kB_tri
    Bn_tri = B_tri ** n_tri
    if mlen3(Phi3_xyz) > n_tri or sos_xlen > n_tri or mlen3(R_tri) > n_tri:
        return False, f"Check 3 Kronecker stride bound failed (xlen={max(mlen3(Phi3_xyz), sos_xlen, mlen3(R_tri))} > n_tri={n_tri})"
    sos_nb = sos_norm_bound_int(cN, cD, M_tri, sos_tri)
    if abs(cPhi) * norm3_at_int(M_tri, Phi3_xyz) + abs(cSOS) * sos_nb + norm3_at_int(M_tri, R_tri) >= B_tri:
        return False, "Check 3 Kronecker coefficient-size bound failed"
    for z in range(-M_tri, M_tri + 1):
        lhs = cPhi * ev3_int(Phi3_xyz, B_tri, Bn_tri, z) + cSOS * eval_sos_int(cN, cD, sos_tri, B_tri, Bn_tri, z)
        rhs = ev3_int(R_tri, B_tri, Bn_tri, z)
        if lhs != rhs:
            return False, f"Check 3 Kronecker slice failed at z={z}"

    # Check 4: exact univariate Lukacs SOS identity at 2d+1 integer points w in [-d .. d]
    for p in Y1_uni:
        if len(p) > d + 1:
            return False, "Check 4 Y1 degree overflow"
    for p in Y2_uni:
        if len(p) > d:
            return False, "Check 4 Y2 degree overflow"
    if len(R_uni) > 2 * d + 1:
        return False, "Check 4 R_uni degree overflow"
    DF3 = DF ** 3
    den_c = cN + cD
    c2d = (2 * cD) ** (2 * d)
    for w in range(-d, d + 1):
        phi2_int = DF3 + two_equal_poly_int(F_int, w)
        xi_num = 2 * cD * w - (cN - cD)
        s1 = sum(ev1_hom_int(xi_num, den_c, d, p) ** 2 for p in Y1_uni)
        s2 = sum(ev1_hom_int(xi_num, den_c, d - 1, p) ** 2 for p in Y2_uni)
        lhsF = c2d * cD * (S_uni ** 2) * (den_c ** (2 * d)) * phi2_int
        lhsY = c2d * DF3 * cD * s1 + c2d * DF3 * (den_c ** 2) * (w + 1) * (cN - cD * w) * s2
        lhs = lhsF + lhsY
        rhs = cD * ev1_hom_int(xi_num, den_c, 2 * d, R_uni)
        if lhs != rhs:
            return False, f"Check 4 failed at w={w}: diff={lhs - rhs}"

    # Check 5: exact strict final inequality in Z
    D_tri = cPhi * cSOS_raw
    D_uni = DF3 * c2d * (S_uni ** 2)
    B_base_num = DF3 + diag_poly_int(F_int)
    n1_R = norm1_int(R_uni)
    n3_R = norm3_int(R_tri)
    lhs5 = (
        B_base_num * D_uni * D_tri
        + (N - 1) * n1_R * DF3 * D_tri
        + (N - 1) * (N - 2) * n3_R * DF3 * D_uni
    )
    rhs5 = N * DF3 * D_uni * D_tri
    B_base = Fraction(B_base_num, DF3)
    eps2 = Fraction(n1_R, D_uni)
    eps3 = Fraction(n3_R, D_tri)
    B_cert = B_base + (N - 1) * eps2 + (N - 1) * (N - 2) * eps3
    if not (lhs5 < rhs5):
        return False, f"Check 5 failed: B_cert={float(B_cert):.8f} >= {N}"

    dt = time.time() - t0
    return True, (
        f"PASS ({dt:.2f}s): N={N}, d={d}, c={cN}/{cD}, "
        f"C1({n_triples} triples)=OK, C2({2*M_box+1} Kron slices)=OK, "
        f"C3({2*M_tri+1} Kron slices)=OK, C4({2*d+1} pts)=OK, "
        f"B_base={float(B_base):.8f}, eps2={float(eps2):.2e}, eps3={float(eps3):.2e}, "
        f"B_cert={float(B_cert):.8f} < {N}"
    )


def run_negative_controls(cert: dict, label: str):
    c_bad_N = copy.deepcopy(cert)
    c_bad_N["N"] = cert["N"] - 1
    ok1, msg1 = verify_cert(c_bad_N)
    if ok1:
        raise RuntimeError(f"NEG CONTROL 1 FAILED (accepted N-1) for {label}")

    c_bad_c = copy.deepcopy(cert)
    # Tighten c strictly inside [1/2, 645/1000] without blowing up cD^3 so Check 3 slice identity itself must reject!
    if cert["cD"] >= 1000:
        c_bad_c["cN"] = cert["cN"] + 1
    else:
        c_bad_c["cN"] = 7
        c_bad_c["cD"] = 11
    ok2, msg2 = verify_cert(c_bad_c)
    if ok2:
        raise RuntimeError(f"NEG CONTROL 2 FAILED (accepted tightened c) for {label}")

    c_bad_sos = copy.deepcopy(cert)
    c_bad_sos["sos_tri"][0][2][0][0][0] += 1
    ok3, msg3 = verify_cert(c_bad_sos)
    if ok3:
        raise RuntimeError(f"NEG CONTROL 3 FAILED (accepted tampered SOS) for {label}")

    c_bad_float = copy.deepcopy(cert)
    c_bad_float["N"] = float(cert["N"]) + 0.25
    ok4, msg4 = verify_cert(c_bad_float)
    if ok4:
        raise RuntimeError(f"NEG CONTROL 4 FAILED (accepted fractional N) for {label}")

    print(f"  [NEG CONTROLS {label}] 4/4 REJECTED as expected ({msg1}; {msg2}; {msg3}; {msg4})")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: independent_verify_certs.py [--from-lean <repo_dir>] | <cert1.json> [cert2.json ...]")
        sys.exit(1)
    t_all = time.time()
    if sys.argv[1] == "--from-lean":
        repo_dir = Path(sys.argv[2]) if len(sys.argv) >= 3 else Path("repo")
        targets = [
            (repo_dir / "TammesBV" / "Cert16Data.lean", "cert16"),
            (repo_dir / "TammesBV" / "Cert18Data.lean", "cert18"),
        ]
        for lean_file, prefix in targets:
            cert = extract_cert_from_lean(lean_file, prefix)
            digest = cert_canonical_sha256(cert)
            ok, msg = verify_cert(cert)
            print(f"[{lean_file.name}:{prefix} sha256={digest[:16]}...] {msg}")
            if not ok:
                sys.exit(2)
            run_negative_controls(cert, f"{lean_file.name}:{prefix}")
            if prefix == "cert16":
                run_extraction_negative_controls(lean_file, prefix)
    else:
        for path in sys.argv[1:]:
            cert = json.loads(open(path).read())
            digest = cert_canonical_sha256(cert)
            ok, msg = verify_cert(cert)
            print(f"[{path} sha256={digest[:16]}...] {msg}")
            if not ok:
                sys.exit(2)
            run_negative_controls(cert, path)
    print(f"ALL INDEPENDENT EXACT-INTEGER KRONECKER VERIFICATIONS + NEGATIVE CONTROLS PASSED! (total wall {time.time() - t_all:.2f}s)")
