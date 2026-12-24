/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.PolyCert

/-!
# TammesBV.CertCheck — Sound Kernel Verifier for Integer 3-Point BV Certificates

Zero `sorry`, zero `native_decide`, zero `Float`.
Verifies an integer Bachoc–Vallentin 3-point certificate `BVIntCert` purely via `decide +kernel`:
1. `checkPhi3Uvt`: proves `3 * DF^3 * ∑_f f.wt * symThreeKernel_f(u,v,t) = ev3 Phi3_e (u+v+t) (uv+vt+tu) (uvt)`
   by exact symmetric small-integer evaluation on `u ≤ v ≤ t` in `[-d/2, ..., d/2]`.
2. `checkPhi3Box`: proves `8^d * ev3 Phi3_e ((1+7X)/4) ((1+9Y)/8) ((1+5Z)/8) = ev3 Phi3_xyz X Y Z`
   by exact multi-slice + 2D Kronecker evaluation.
3. `checkTriSOS`: proves `cPhi * ev3 Phi3_xyz X Y Z + sos(X, Y, Z) = ev3 R_tri X Y Z`
   by exact multi-slice + 2D Kronecker evaluation (`decide +kernel`), giving `Φ₃ ≤ norm3 R_tri / D_tri` on `Δ_c`.
4. `checkUniSOS`: proves `D_uni * (1 + ∑ F_k twoEqual_k(w)) + sos_uni(w) = ev1 R_uni xi`
   by exact integer evaluation on `2d + 1` integers `w ∈ [-d, ..., d]`, giving `Φ₂ ≤ norm1 R_uni / D_uni` on `[-1, c]`.
5. Inline strict-bound check in `checkBVIntCert`: proves `B_base + (N - 1) * ε₂ + (N - 1) * (N - 2) * ε₃ < N`.
-/

@[expose] public section

namespace TammesBV

open scoped BigOperators
open Polynomial

/-! ## Section 1: Certificate Data Structures -/

/-- One weighted 3-point SOS term in shifted box coordinates `(X, Y, Z) ∈ [-1, 1]³`.
    `wIdx ∈ 0..4` selects the Schmüdgen weight `W_w`;
    `eType = 1` is `p²`; `eType = 2` is `Δ² * p²`; `eType = 3` is `G11 * p² + 2 * G12 * p * q + G22 * q²`. -/
structure SosTerm3 where
  wIdx : ℕ
  eType : ℕ
  p : P3
  q : P3

/-- Complete integer-scaled Bachoc–Vallentin 3-point certificate. -/
structure BVIntCert where
  N : ℕ
  d : ℕ
  cN : ℤ
  cD : ℤ
  DF : ℤ
  /-- Rank-1 3-point blocks `(k, wt_num, v_nums)` representing `wt = wt_num / DF`, `v_i = v_nums[i] / DF`. -/
  F_int : List (ℕ × ℤ × List ℤ)
  /-- Exact `3 * DF^3 * Φ₃` as integer polynomial in `(e₁, e₂, e₃)` with `a + b + c ≤ d`. -/
  Phi3_e : P3
  /-- Exact `8^d * 3 * DF^3 * Φ₃` as integer polynomial in `(X, Y, Z)`. -/
  Phi3_xyz : P3
  /-- Scale factor `S_tri` for SOS polynomials `p, q` in `(X, Y, Z)` (`p_real = p / S_tri`). -/
  S_tri : ℤ
  /-- Common positive divisor `g_tri` of `cPhi_raw` and `cSOS_raw` to keep `R_tri` and `kB_tri` compact. -/
  g_tri : ℤ
  /-- Chunked 3-point SOS terms in `(X, Y, Z)` scaled by `S_tri` (avoiding `List.flatten` in kernel). -/
  sos_tri : List (List SosTerm3)
  /-- Exact integer residual `R_tri` in `(X, Y, Z)`. -/
  R_tri : P3
  /-- Kronecker parameters for Check 2 (`Phi3_e` vs `Phi3_xyz`) and Check 3 (`TriSOS`). -/
  kB_box : ℕ
  n_box : ℕ
  kB_tri : ℕ
  n_tri : ℕ
  /-- Univariate SOS scale `S_uni` and integer factors `Y1_uni, Y2_uni : List P1` in `ξ = (2w - (c-1))/(c+1)`. -/
  S_uni : ℤ
  Y1_uni : List P1
  Y2_uni : List P1
  /-- Exact integer residual `R_uni` in `ξ`. -/
  R_uni : P1

/-! ## Section 2: Exact `P3` Weight Polynomials in Shifted Box `(X, Y, Z)` -/

/-- `4 * e₁ = 1 + 7 X` as `P3`. -/
def E1_4 : P3 := [[[1, 7]]]
/-- `8 * e₂ = 1 + 9 Y` as `P3`. -/
def E2_8 : P3 := [[[1], [9]]]
/-- `8 * e₃ = 1 + 5 Z` as `P3`. -/
def E3_8 : P3 := [[[1]], [[5]]]

lemma ev3_E1_4 (X Y Z : ℝ) : ev3 E1_4 X Y Z = 1 + 7 * X := by
  simp [E1_4, ev3, ev2, ev1]; ring

lemma ev3_E2_8 (X Y Z : ℝ) : ev3 E2_8 X Y Z = 1 + 9 * Y := by
  simp [E2_8, ev3, ev2, ev1]; ring

lemma ev3_E3_8 (X Y Z : ℝ) : ev3 E3_8 X Y Z = 1 + 5 * Z := by
  simp [E3_8, ev3, ev2, ev1]; ring

/-- Scaled integer weight polynomials `W_int cN cD wIdx : P3` such that
    `ev3 (W_int cN cD wIdx) X Y Z = W_den cD wIdx * W_w(u, v, t)` where `W_den cD wIdx > 0`!
    Common denominator across all 5 weights is `D_W cD := 512 * cD^3`, so we multiply each by
    its cofactor directly so ALL 5 have the SAME denominator `512 * cD^3`! -/
def W_den (cD : ℤ) : ℤ := 512 * cD ^ 3

/-- Exact integer `512 * cD^3 * W_w(u, v, t)` as `P3` in `(X, Y, Z)`. -/
def W_poly (cN cD : ℤ) : ℕ → P3
  | 0 => [[[512 * cD ^ 3]]]
  | 1 =>
    -- 16 * cD * W₁ = 48*cN + 4*(cN - cD)*E1_4 - cD*E1_4^2 + 4*cD*E2_8; multiply by 32*cD^2!
    let w1_16 := add3 (add3 (add3 [[[48 * cN]]] (smul3 (4 * (cN - cD)) E1_4))
                      (smul3 (-cD) (mul3 E1_4 E1_4)))
                      (smul3 (4 * cD) E2_8)
    smul3 (32 * cD ^ 2) w1_16
  | 2 =>
    -- 64 * cD^2 * W₂ = 192*cN^2 + 32*cN*(cN-cD)*E1_4 - 8*cN*cD*E1_4^2
    --   + (32*cN*cD + 8*(cN-cD)^2)*E2_8 - 2*cD*(cN-cD)*E1_4*E2_8
    --   + 24*cD*(cN-cD)*E3_8 + cD^2*E2_8^2 - 4*cD^2*E1_4*E3_8; multiply by 8*cD!
    let p0 := [[[192 * cN ^ 2]]]
    let p1 := smul3 (32 * cN * (cN - cD)) E1_4
    let p2 := smul3 (-8 * cN * cD) (mul3 E1_4 E1_4)
    let p3 := smul3 (32 * cN * cD + 8 * (cN - cD) ^ 2) E2_8
    let p4 := smul3 (-2 * cD * (cN - cD)) (mul3 E1_4 E2_8)
    let p5 := smul3 (24 * cD * (cN - cD)) E3_8
    let p6 := smul3 (cD ^ 2) (mul3 E2_8 E2_8)
    let p7 := smul3 (-4 * cD ^ 2) (mul3 E1_4 E3_8)
    smul3 (8 * cD) (add3 (add3 (add3 (add3 (add3 (add3 (add3 p0 p1) p2) p3) p4) p5) p6) p7)
  | 3 =>
    -- 512 * cD^3 * W₃ = 8 * (8 + 2*E1_4 + E2_8 + E3_8) * (8*cN^3 - 2*cN^2*cD*E1_4 + cN*cD^2*E2_8 - cD^3*E3_8)
    let f1 := add3 (add3 (add3 [[[8]]] (smul3 2 E1_4)) E2_8) E3_8
    let f2 := add3 (add3 (add3 [[[8 * cN ^ 3]]] (smul3 (-2 * cN ^ 2 * cD) E1_4))
                   (smul3 (cN * cD ^ 2) E2_8)) (smul3 (-cD ^ 3) E3_8)
    smul3 8 (mul3 f1 f2)
  | 4 =>
    -- 16 * W₄ = 16 + 4*E3_8 - E1_4^2 + 4*E2_8; multiply by 32*cD^3!
    let w4_16 := add3 (add3 (add3 [[[16]]] (smul3 4 E3_8))
                      (smul3 (-1) (mul3 E1_4 E1_4))) (smul3 4 E2_8)
    smul3 (32 * cD ^ 3) w4_16
  | _ => []

/-- Common denominator for the irrep factors `1`, `Δ²`, `(G11, G12, G22)` is `1024`! -/
def E_den : ℤ := 1024

/-- `1024 * Δ²` as `P3` in `(X, Y, Z)`. -/
def Delta2_poly : P3 :=
  let e1sq := mul3 E1_4 E1_4
  let e2sq := mul3 E2_8 E2_8
  let t1 := mul3 e1sq e2sq
  let t2 := smul3 (-8) (mul3 e2sq E2_8)
  let t3 := smul3 (-8) (mul3 (mul3 e1sq E1_4) E3_8)
  let t4 := smul3 (-432) (mul3 E3_8 E3_8)
  let t5 := smul3 72 (mul3 (mul3 E1_4 E2_8) E3_8)
  add3 (add3 (add3 (add3 t1 t2) t3) t4) t5

/-- `1024 * G11`, `1024 * G12`, `1024 * G22` as `P3` in `(X, Y, Z)`. -/
def G11_poly : P3 := add3 (smul3 128 (mul3 E1_4 E1_4)) (smul3 (-768) E2_8)
def G12_poly : P3 := add3 (smul3 1152 E3_8) (smul3 (-32) (mul3 E1_4 E2_8))
def G22_poly : P3 := add3 (smul3 32 (mul3 E2_8 E2_8)) (smul3 (-192) (mul3 E1_4 E3_8))

lemma ev3_W_poly_nonneg {cN cD : ℤ} (hcD : 0 < cD) {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ (cN : ℝ) / (cD : ℝ))
    (hv1 : -1 ≤ v) (hv2 : v ≤ (cN : ℝ) / (cD : ℝ))
    (ht1 : -1 ≤ t) (ht2 : t ≤ (cN : ℝ) / (cD : ℝ))
    (hgram : 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) (wIdx : ℕ) :
    let e1 := u + v + t
    let e2 := u * v + v * t + t * u
    let e3 := u * v * t
    0 ≤ ev3 (W_poly cN cD wIdx) ((4 * e1 - 1) / 7) ((8 * e2 - 1) / 9) ((8 * e3 - 1) / 5) := by
  intro e1 e2 e3
  set X := (4 * e1 - 1) / 7
  set Y := (8 * e2 - 1) / 9
  set Z := (8 * e3 - 1) / 5
  have hE1 : ev3 E1_4 X Y Z = 4 * e1 := by rw [ev3_E1_4]; dsimp [X]; ring
  have hE2 : ev3 E2_8 X Y Z = 8 * e2 := by rw [ev3_E2_8]; dsimp [Y]; ring
  have hE3 : ev3 E3_8 X Y Z = 8 * e3 := by rw [ev3_E3_8]; dsimp [Z]; ring
  have hcD_pos : (0 : ℝ) < (cD : ℝ) := by exact_mod_cast hcD
  have hcD_ne : (cD : ℝ) ≠ 0 := ne_of_gt hcD_pos
  have hw := schmudgen_weights_nonneg hu1 hu2 hv1 hv2 ht1 ht2 hgram
  obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := hw
  match wIdx with
  | 0 =>
    simp only [W_poly, ev3, ev2, ev1, mul_zero, add_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    positivity
  | 1 =>
    have hval : ev3 (W_poly cN cD 1) X Y Z =
        512 * (cD : ℝ) ^ 3 * (3 * ((cN : ℝ) / cD) + ((cN : ℝ) / cD - 1) * e1 - e1 ^ 2 + 2 * e2) := by
      simp only [W_poly, ev3_smul, ev3_add, ev3_mul, hE1, hE2, ev3, ev2, ev1, mul_zero, add_zero]
      push_cast; field_simp [hcD_ne]; ring
    rw [hval]
    exact mul_nonneg (by positivity) hw1
  | 2 =>
    have hval : ev3 (W_poly cN cD 2) X Y Z =
        512 * (cD : ℝ) ^ 3 * (3 * ((cN : ℝ) / cD) ^ 2 + 2 * ((cN : ℝ) / cD) * ((cN : ℝ) / cD - 1) * e1
          - 2 * ((cN : ℝ) / cD) * e1 ^ 2 + (4 * ((cN : ℝ) / cD) + ((cN : ℝ) / cD - 1) ^ 2) * e2
          - ((cN : ℝ) / cD - 1) * e1 * e2 + 3 * ((cN : ℝ) / cD - 1) * e3 + e2 ^ 2 - 2 * e1 * e3) := by
      simp only [W_poly, ev3_smul, ev3_add, ev3_mul, hE1, hE2, hE3, ev3, ev2, ev1, mul_zero, add_zero]
      push_cast; field_simp [hcD_ne]; ring
    rw [hval]
    exact mul_nonneg (by positivity) hw2
  | 3 =>
    have hval : ev3 (W_poly cN cD 3) X Y Z =
        512 * (cD : ℝ) ^ 3 * ((1 + e1 + e2 + e3) *
          (((cN : ℝ) / cD) ^ 3 - ((cN : ℝ) / cD) ^ 2 * e1 + ((cN : ℝ) / cD) * e2 - e3)) := by
      simp only [W_poly, ev3_smul, ev3_add, ev3_mul, hE1, hE2, hE3, ev3, ev2, ev1, mul_zero, add_zero]
      push_cast; field_simp [hcD_ne]; ring
    rw [hval]
    exact mul_nonneg (by positivity) hw3
  | 4 =>
    have hval : ev3 (W_poly cN cD 4) X Y Z =
        512 * (cD : ℝ) ^ 3 * (1 + 2 * e3 - e1 ^ 2 + 2 * e2) := by
      simp only [W_poly, ev3_smul, ev3_add, ev3_mul, hE1, hE2, hE3, ev3, ev2, ev1, mul_zero, add_zero]
      push_cast; ring
    rw [hval]
    exact mul_nonneg (by positivity) hw4
  | _ + 5 => simp [W_poly, ev3]

lemma ev3_Delta2_nonneg (u v t : ℝ) :
    let e1 := u + v + t; let e2 := u * v + v * t + t * u; let e3 := u * v * t
    0 ≤ ev3 Delta2_poly ((4 * e1 - 1) / 7) ((8 * e2 - 1) / 9) ((8 * e3 - 1) / 5) := by
  intro e1 e2 e3
  set X := (4 * e1 - 1) / 7; set Y := (8 * e2 - 1) / 9; set Z := (8 * e3 - 1) / 5
  have hE1 : ev3 E1_4 X Y Z = 4 * e1 := by rw [ev3_E1_4]; dsimp [X]; ring
  have hE2 : ev3 E2_8 X Y Z = 8 * e2 := by rw [ev3_E2_8]; dsimp [Y]; ring
  have hE3 : ev3 E3_8 X Y Z = 8 * e3 := by rw [ev3_E3_8]; dsimp [Z]; ring
  have hval : ev3 Delta2_poly X Y Z =
      1024 * (e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3) := by
    simp only [Delta2_poly, ev3_add, ev3_smul, ev3_mul, hE1, hE2, hE3]; push_cast; ring
  rw [hval]
  exact mul_nonneg (by norm_num) (disc_nonneg u v t)

lemma ev3_irrep2_nonneg (u v t p q : ℝ) :
    let e1 := u + v + t; let e2 := u * v + v * t + t * u; let e3 := u * v * t
    let X := (4 * e1 - 1) / 7; let Y := (8 * e2 - 1) / 9; let Z := (8 * e3 - 1) / 5
    0 ≤ ev3 G11_poly X Y Z * p ^ 2 + 2 * ev3 G12_poly X Y Z * p * q + ev3 G22_poly X Y Z * q ^ 2 := by
  intro e1 e2 e3 X Y Z
  have hE1 : ev3 E1_4 X Y Z = 4 * e1 := by rw [ev3_E1_4]; dsimp [X]; ring
  have hE2 : ev3 E2_8 X Y Z = 8 * e2 := by rw [ev3_E2_8]; dsimp [Y]; ring
  have hE3 : ev3 E3_8 X Y Z = 8 * e3 := by rw [ev3_E3_8]; dsimp [Z]; ring
  have hval : ev3 G11_poly X Y Z * p ^ 2 + 2 * ev3 G12_poly X Y Z * p * q + ev3 G22_poly X Y Z * q ^ 2 =
      1024 * (2 * (e1 ^ 2 - 3 * e2) * p ^ 2 + 2 * (9 * e3 - e1 * e2) * p * q
        + 2 * (e2 ^ 2 - 3 * e1 * e3) * q ^ 2) := by
    simp only [G11_poly, G12_poly, G22_poly, ev3_add, ev3_smul, ev3_mul, hE1, hE2, hE3]; push_cast; ring
  rw [hval]
  exact mul_nonneg (by norm_num) (irrep2_nonneg u v t p q)

/-! ## Section 3: Packed SOS Evaluators (`sosPoly`, `sosZ`, `sosN`, `sosL`, `sosLen`) -/

def termPoly (cN cD : ℤ) (t : SosTerm3) : P3 :=
  let W := W_poly cN cD t.wIdx
  match t.eType with
  | 1 => mul3 W (smul3 1024 (mul3 t.p t.p))
  | 2 => mul3 W (mul3 Delta2_poly (mul3 t.p t.p))
  | 3 =>
    let pp := mul3 t.p t.p
    let pq := mul3 t.p t.q
    let qq := mul3 t.q t.q
    mul3 W (add3 (add3 (mul3 G11_poly pp) (smul3 2 (mul3 G12_poly pq))) (mul3 G22_poly qq))
  | _ => []

def sosPoly (cN cD : ℤ) : List SosTerm3 → P3
  | [] => []
  | t :: ts => add3 (termPoly cN cD t) (sosPoly cN cD ts)

/-- Fast packed integer evaluation of `sosPoly` (precomputes weight values at `(Bx, By, Bz)` once!). -/
def sosZ_aux (W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz : ℤ) : List SosTerm3 → ℤ
  | [] => 0
  | t :: ts =>
    let w := match t.wIdx with
      | 0 => W0 | 1 => W1 | 2 => W2 | 3 => W3 | 4 => W4 | _ => 0
    let sq := match t.eType with
      | 1 => let pv := evZ3 Bx By Bz t.p; 1024 * (pv * pv)
      | 2 => let pv := evZ3 Bx By Bz t.p; D2 * (pv * pv)
      | 3 =>
        let pv := evZ3 Bx By Bz t.p
        let qv := evZ3 Bx By Bz t.q
        G11 * (pv * pv) + 2 * (G12 * (pv * qv)) + G22 * (qv * qv)
      | _ => 0
    w * sq + sosZ_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz ts

def sosZ (cN cD Bx By Bz : ℤ) (ts : List SosTerm3) : ℤ :=
  sosZ_aux
    (evZ3 Bx By Bz (W_poly cN cD 0)) (evZ3 Bx By Bz (W_poly cN cD 1))
    (evZ3 Bx By Bz (W_poly cN cD 2)) (evZ3 Bx By Bz (W_poly cN cD 3))
    (evZ3 Bx By Bz (W_poly cN cD 4))
    (evZ3 Bx By Bz Delta2_poly) (evZ3 Bx By Bz G11_poly)
    (evZ3 Bx By Bz G12_poly) (evZ3 Bx By Bz G22_poly) Bx By Bz ts

def sosN_aux (nW0 nW1 nW2 nW3 nW4 nD2 nG11 nG12 nG22 M : ℤ) : List SosTerm3 → ℤ
  | [] => 0
  | t :: ts =>
    let nw := match t.wIdx with
      | 0 => nW0 | 1 => nW1 | 2 => nW2 | 3 => nW3 | 4 => nW4 | _ => 0
    let nsq := match t.eType with
      | 1 => let np := norm3At M t.p; 1024 * (np * np)
      | 2 => let np := norm3At M t.p; nD2 * (np * np)
      | 3 =>
        let np := norm3At M t.p; let nq := norm3At M t.q
        nG11 * (np * np) + 2 * (nG12 * (np * nq)) + nG22 * (nq * nq)
      | _ => 0
    nw * nsq + sosN_aux nW0 nW1 nW2 nW3 nW4 nD2 nG11 nG12 nG22 M ts

def sosN (cN cD M : ℤ) (ts : List SosTerm3) : ℤ :=
  sosN_aux
    (norm3At M (W_poly cN cD 0)) (norm3At M (W_poly cN cD 1))
    (norm3At M (W_poly cN cD 2)) (norm3At M (W_poly cN cD 3))
    (norm3At M (W_poly cN cD 4))
    (norm3At M Delta2_poly) (norm3At M G11_poly)
    (norm3At M G12_poly) (norm3At M G22_poly) M ts

def sosL_aux (lW0 lW1 lW2 lW3 lW4 lD2 lG11 lG12 lG22 : ℕ) : List SosTerm3 → ℕ
  | [] => 0
  | t :: ts =>
    let lw := match t.wIdx with
      | 0 => lW0 | 1 => lW1 | 2 => lW2 | 3 => lW3 | 4 => lW4 | _ => 0
    let lsq := match t.eType with
      | 1 => let lp := mlen3 t.p; lp + lp
      | 2 => let lp := mlen3 t.p; lD2 + (lp + lp)
      | 3 =>
        let lp := mlen3 t.p; let lq := mlen3 t.q
        max (max (lG11 + (lp + lp)) (lG12 + (lp + lq))) (lG22 + (lq + lq))
      | _ => 0
    max (lw + lsq) (sosL_aux lW0 lW1 lW2 lW3 lW4 lD2 lG11 lG12 lG22 ts)

def sosL (cN cD : ℤ) (ts : List SosTerm3) : ℕ :=
  sosL_aux
    (mlen3 (W_poly cN cD 0)) (mlen3 (W_poly cN cD 1))
    (mlen3 (W_poly cN cD 2)) (mlen3 (W_poly cN cD 3))
    (mlen3 (W_poly cN cD 4))
    (mlen3 Delta2_poly) (mlen3 G11_poly) (mlen3 G12_poly) (mlen3 G22_poly) ts

def sosLen_aux (zW0 zW1 zW2 zW3 zW4 zD2 zG11 zG12 zG22 : ℕ) : List SosTerm3 → ℕ
  | [] => 0
  | t :: ts =>
    let zw := match t.wIdx with
      | 0 => zW0 | 1 => zW1 | 2 => zW2 | 3 => zW3 | 4 => zW4 | _ => 0
    let zsq := match t.eType with
      | 1 => let zp := t.p.length; zp + zp
      | 2 => let zp := t.p.length; zD2 + (zp + zp)
      | 3 =>
        let zp := t.p.length; let zq := t.q.length
        max (max (zG11 + (zp + zp)) (zG12 + (zp + zq))) (zG22 + (zq + zq))
      | _ => 0
    max (zw + zsq) (sosLen_aux zW0 zW1 zW2 zW3 zW4 zD2 zG11 zG12 zG22 ts)

def sosLen (cN cD : ℤ) (ts : List SosTerm3) : ℕ :=
  sosLen_aux
    (W_poly cN cD 0).length (W_poly cN cD 1).length
    (W_poly cN cD 2).length (W_poly cN cD 3).length
    (W_poly cN cD 4).length
    Delta2_poly.length G11_poly.length G12_poly.length G22_poly.length ts

lemma ev3_sosPoly_nonneg {cN cD : ℤ} (hcD : 0 < cD) {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ (cN : ℝ) / (cD : ℝ))
    (hv1 : -1 ≤ v) (hv2 : v ≤ (cN : ℝ) / (cD : ℝ))
    (ht1 : -1 ≤ t) (ht2 : t ≤ (cN : ℝ) / (cD : ℝ))
    (hgram : 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) (ts : List SosTerm3) :
    let e1 := u + v + t; let e2 := u * v + v * t + t * u; let e3 := u * v * t
    0 ≤ ev3 (sosPoly cN cD ts) ((4 * e1 - 1) / 7) ((8 * e2 - 1) / 9) ((8 * e3 - 1) / 5) := by
  intro e1 e2 e3
  set X := (4 * e1 - 1) / 7; set Y := (8 * e2 - 1) / 9; set Z := (8 * e3 - 1) / 5
  induction ts with
  | nil => simp [sosPoly, ev3]
  | cons tm rest ih =>
    simp only [sosPoly, ev3_add]
    refine add_nonneg ?_ ih
    have hw := ev3_W_poly_nonneg hcD hu1 hu2 hv1 hv2 ht1 ht2 hgram tm.wIdx
    dsimp only [termPoly]
    match tm.eType with
    | 1 =>
      simp only [ev3_mul, ev3_smul]; push_cast
      exact mul_nonneg hw (mul_nonneg (by norm_num) (mul_self_nonneg _))
    | 2 =>
      simp only [ev3_mul]
      exact mul_nonneg hw (mul_nonneg (ev3_Delta2_nonneg u v t) (mul_self_nonneg _))
    | 3 =>
      simp only [ev3_mul, ev3_add, ev3_smul]; push_cast
      have hirr := ev3_irrep2_nonneg u v t (ev3 tm.p X Y Z) (ev3 tm.q X Y Z)
      have hsq : ev3 G11_poly X Y Z * (ev3 tm.p X Y Z * ev3 tm.p X Y Z)
          + 2 * (ev3 G12_poly X Y Z * (ev3 tm.p X Y Z * ev3 tm.q X Y Z))
          + ev3 G22_poly X Y Z * (ev3 tm.q X Y Z * ev3 tm.q X Y Z) =
          ev3 G11_poly X Y Z * (ev3 tm.p X Y Z) ^ 2
          + 2 * ev3 G12_poly X Y Z * ev3 tm.p X Y Z * ev3 tm.q X Y Z
          + ev3 G22_poly X Y Z * (ev3 tm.q X Y Z) ^ 2 := by ring
      rw [hsq]; exact mul_nonneg hw hirr
    | _ + 4 => simp [ev3]
    | 0 => simp [ev3]

lemma evZ3_sosPoly (cN cD Bx By Bz : ℤ) (ts : List SosTerm3) :
    evZ3 Bx By Bz (sosPoly cN cD ts) = sosZ cN cD Bx By Bz ts := by
  have hcast : ((evZ3 Bx By Bz (sosPoly cN cD ts) : ℤ) : ℝ) = ((sosZ cN cD Bx By Bz ts : ℤ) : ℝ) := by
    unfold sosZ
    induction ts with
    | nil => simp [sosPoly, sosZ_aux, evZ3]
    | cons tm rest ih =>
      simp only [sosPoly, sosZ_aux, cast_evZ3, ev3_add, Int.cast_add, Int.cast_mul]
      rw [← cast_evZ3 Bx By Bz (sosPoly cN cD rest), ih]
      congr 1
      have hw : (match tm.wIdx with
          | 0 => (evZ3 Bx By Bz (W_poly cN cD 0) : ℝ)
          | 1 => (evZ3 Bx By Bz (W_poly cN cD 1) : ℝ)
          | 2 => (evZ3 Bx By Bz (W_poly cN cD 2) : ℝ)
          | 3 => (evZ3 Bx By Bz (W_poly cN cD 3) : ℝ)
          | 4 => (evZ3 Bx By Bz (W_poly cN cD 4) : ℝ)
          | _ => 0) = ev3 (W_poly cN cD tm.wIdx) (Bx : ℝ) (By : ℝ) (Bz : ℝ) := by
        rcases tm with ⟨w, _, _, _⟩
        match w with
        | 0 | 1 | 2 | 3 | 4 => simp [cast_evZ3]
        | _ + 5 => simp [W_poly, ev3]
      rcases tm with ⟨w, e, p, q⟩
      dsimp only [termPoly]
      match e with
      | 1 =>
        simp only [ev3_mul, ev3_smul, cast_evZ3, Int.cast_mul, Int.cast_ofNat]
        rw [← hw]; match w with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp
      | 2 =>
        simp only [ev3_mul, cast_evZ3, Int.cast_mul]
        rw [← hw]; match w with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp
      | 3 =>
        simp only [ev3_mul, ev3_add, ev3_smul, cast_evZ3, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        rw [← hw]; match w with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp
      | 0 => simp [ev3]
      | _ + 4 => simp [ev3]
  exact_mod_cast hcast

lemma norm3At_sosPoly {M : ℤ} (hM : 0 ≤ M) (cN cD : ℤ) (ts : List SosTerm3) :
    norm3At M (sosPoly cN cD ts) ≤ sosN cN cD M ts := by
  unfold sosN
  induction ts with
  | nil => simp [sosPoly, sosN_aux, norm3At]
  | cons tm rest ih =>
    simp only [sosPoly, sosN_aux]
    refine (norm3At_add hM _ _).trans (add_le_add ?_ ih)
    rcases tm with ⟨w, e, p, q⟩
    have hw : norm3At M (W_poly cN cD w) ≤ match w with
        | 0 => norm3At M (W_poly cN cD 0) | 1 => norm3At M (W_poly cN cD 1)
        | 2 => norm3At M (W_poly cN cD 2) | 3 => norm3At M (W_poly cN cD 3)
        | 4 => norm3At M (W_poly cN cD 4) | _ => 0 := by
      match w with
      | 0 | 1 | 2 | 3 | 4 => exact le_rfl
      | _ + 5 => simp [W_poly, norm3At]
    have hw_nn : 0 ≤ norm3At M (W_poly cN cD w) := norm3At_nonneg hM _
    dsimp only [termPoly]
    match e with
    | 1 =>
      refine (norm3At_mul hM _ _).trans ?_
      rw [norm3At_smul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 1024)]
      have h1 : norm3At M (mul3 p p) ≤ norm3At M p * norm3At M p := norm3At_mul hM p p
      have h2 : 1024 * norm3At M (mul3 p p) ≤ 1024 * (norm3At M p * norm3At M p) := by nlinarith
      exact mul_le_mul hw h2 (by nlinarith [norm3At_nonneg hM (mul3 p p)]) (le_trans hw_nn hw)
    | 2 =>
      refine (norm3At_mul hM _ _).trans ?_
      have h1 : norm3At M (mul3 Delta2_poly (mul3 p p)) ≤
          norm3At M Delta2_poly * (norm3At M p * norm3At M p) :=
        (norm3At_mul hM _ _).trans (mul_le_mul_of_nonneg_left (norm3At_mul hM p p) (norm3At_nonneg hM _))
      exact mul_le_mul hw h1 (norm3At_nonneg hM _) (le_trans hw_nn hw)
    | 3 =>
      refine (norm3At_mul hM _ _).trans ?_
      have h1 : norm3At M (mul3 G11_poly (mul3 p p)) ≤ norm3At M G11_poly * (norm3At M p * norm3At M p) :=
        (norm3At_mul hM _ _).trans (mul_le_mul_of_nonneg_left (norm3At_mul hM p p) (norm3At_nonneg hM _))
      have h2 : norm3At M (smul3 2 (mul3 G12_poly (mul3 p q))) ≤ 2 * (norm3At M G12_poly * (norm3At M p * norm3At M q)) := by
        rw [norm3At_smul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        have := (norm3At_mul hM G12_poly (mul3 p q)).trans
          (mul_le_mul_of_nonneg_left (norm3At_mul hM p q) (norm3At_nonneg hM _))
        linarith
      have h3 : norm3At M (mul3 G22_poly (mul3 q q)) ≤ norm3At M G22_poly * (norm3At M q * norm3At M q) :=
        (norm3At_mul hM _ _).trans (mul_le_mul_of_nonneg_left (norm3At_mul hM q q) (norm3At_nonneg hM _))
      have hsum : norm3At M (add3 (add3 (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q))))
          (mul3 G22_poly (mul3 q q))) ≤
          norm3At M G11_poly * (norm3At M p * norm3At M p)
          + 2 * (norm3At M G12_poly * (norm3At M p * norm3At M q))
          + norm3At M G22_poly * (norm3At M q * norm3At M q) := by
        have ha := norm3At_add hM (add3 (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q))))
          (mul3 G22_poly (mul3 q q))
        have hb := norm3At_add hM (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q)))
        linarith
      exact mul_le_mul hw hsum (norm3At_nonneg hM _) (le_trans hw_nn hw)
    | 0 => simp [norm3At]
    | _ + 4 => simp [norm3At]

lemma mlen3_sosPoly (cN cD : ℤ) (ts : List SosTerm3) :
    mlen3 (sosPoly cN cD ts) ≤ sosL cN cD ts := by
  unfold sosL
  induction ts with
  | nil => simp [sosPoly, sosL_aux, mlen3]
  | cons tm rest ih =>
    rcases tm with ⟨w, e, p, q⟩
    simp only [sosPoly, sosL_aux]
    refine (mlen3_add _ _).trans (max_le_max ?_ ih)
    have hw : mlen3 (W_poly cN cD w) ≤ match w with
        | 0 => mlen3 (W_poly cN cD 0) | 1 => mlen3 (W_poly cN cD 1)
        | 2 => mlen3 (W_poly cN cD 2) | 3 => mlen3 (W_poly cN cD 3)
        | 4 => mlen3 (W_poly cN cD 4) | _ => 0 := by
      match w with | 0 | 1 | 2 | 3 | 4 => exact le_rfl | _ + 5 => simp [W_poly, mlen3]
    match e with
    | 1 =>
      simp only [termPoly]
      have h1 := mlen3_mul (W_poly cN cD w) (smul3 1024 (mul3 p p))
      rw [mlen3_smul] at h1; have h2 := mlen3_mul p p; omega
    | 2 =>
      simp only [termPoly]
      have h1 := mlen3_mul (W_poly cN cD w) (mul3 Delta2_poly (mul3 p p))
      have h2 := mlen3_mul Delta2_poly (mul3 p p); have h3 := mlen3_mul p p; omega
    | 3 =>
      simp only [termPoly]
      have h0 := mlen3_mul (W_poly cN cD w)
        (add3 (add3 (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q)))) (mul3 G22_poly (mul3 q q)))
      have ha := mlen3_add (add3 (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q)))) (mul3 G22_poly (mul3 q q))
      have hb := mlen3_add (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q)))
      rw [mlen3_smul] at hb
      have h1 := mlen3_mul G11_poly (mul3 p p); have h1' := mlen3_mul p p
      have h2 := mlen3_mul G12_poly (mul3 p q); have h2' := mlen3_mul p q
      have h3 := mlen3_mul G22_poly (mul3 q q); have h3' := mlen3_mul q q
      omega
    | 0 => simp [termPoly, mlen3]
    | _ + 4 => simp [termPoly, mlen3]

lemma length_sosPoly (cN cD : ℤ) (ts : List SosTerm3) :
    (sosPoly cN cD ts).length ≤ sosLen cN cD ts := by
  unfold sosLen
  induction ts with
  | nil => simp [sosPoly, sosLen_aux]
  | cons tm rest ih =>
    rcases tm with ⟨w, e, p, q⟩
    simp only [sosPoly, sosLen_aux]
    rw [length_add3]
    refine max_le_max ?_ ih
    have hw : (W_poly cN cD w).length ≤ match w with
        | 0 => (W_poly cN cD 0).length | 1 => (W_poly cN cD 1).length
        | 2 => (W_poly cN cD 2).length | 3 => (W_poly cN cD 3).length
        | 4 => (W_poly cN cD 4).length | _ => 0 := by
      match w with | 0 | 1 | 2 | 3 | 4 => exact le_rfl | _ + 5 => simp [W_poly]
    match e with
    | 1 =>
      simp only [termPoly]
      have h1 := length_mul3 (W_poly cN cD w) (smul3 1024 (mul3 p p))
      rw [length_smul3] at h1; have h2 := length_mul3 p p; omega
    | 2 =>
      simp only [termPoly]
      have h1 := length_mul3 (W_poly cN cD w) (mul3 Delta2_poly (mul3 p p))
      have h2 := length_mul3 Delta2_poly (mul3 p p); have h3 := length_mul3 p p; omega
    | 3 =>
      simp only [termPoly]
      have h0 := length_mul3 (W_poly cN cD w)
        (add3 (add3 (mul3 G11_poly (mul3 p p)) (smul3 2 (mul3 G12_poly (mul3 p q)))) (mul3 G22_poly (mul3 q q)))
      rw [length_add3, length_add3, length_smul3] at h0
      have h1 := length_mul3 G11_poly (mul3 p p); have h1' := length_mul3 p p
      have h2 := length_mul3 G12_poly (mul3 p q); have h2' := length_mul3 p q
      have h3 := length_mul3 G22_poly (mul3 q q); have h3' := length_mul3 q q
      omega
    | 0 => simp [termPoly]
    | _ + 4 => simp [termPoly]

/-- Chunked SOS polynomial (sums chunks without flattening lists in the kernel). -/
def sosPolyC (cN cD : ℤ) : List (List SosTerm3) → P3
  | [] => []
  | ch :: cs => add3 (sosPoly cN cD ch) (sosPolyC cN cD cs)

def sosZC_aux (W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz : ℤ) : List (List SosTerm3) → ℤ
  | [] => 0
  | ch :: cs =>
    sosZ_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz ch +
    sosZC_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz cs

def sosZC (cN cD Bx By Bz : ℤ) (cs : List (List SosTerm3)) : ℤ :=
  sosZC_aux
    (evZ3 Bx By Bz (W_poly cN cD 0)) (evZ3 Bx By Bz (W_poly cN cD 1))
    (evZ3 Bx By Bz (W_poly cN cD 2)) (evZ3 Bx By Bz (W_poly cN cD 3))
    (evZ3 Bx By Bz (W_poly cN cD 4))
    (evZ3 Bx By Bz Delta2_poly) (evZ3 Bx By Bz G11_poly)
    (evZ3 Bx By Bz G12_poly) (evZ3 Bx By Bz G22_poly) Bx By Bz cs

def sosNC_aux (nW0 nW1 nW2 nW3 nW4 nD2 nG11 nG12 nG22 M : ℤ) : List (List SosTerm3) → ℤ
  | [] => 0
  | ch :: cs =>
    sosN_aux nW0 nW1 nW2 nW3 nW4 nD2 nG11 nG12 nG22 M ch +
    sosNC_aux nW0 nW1 nW2 nW3 nW4 nD2 nG11 nG12 nG22 M cs

def sosNC (cN cD M : ℤ) (cs : List (List SosTerm3)) : ℤ :=
  sosNC_aux
    (norm3At M (W_poly cN cD 0)) (norm3At M (W_poly cN cD 1))
    (norm3At M (W_poly cN cD 2)) (norm3At M (W_poly cN cD 3))
    (norm3At M (W_poly cN cD 4))
    (norm3At M Delta2_poly) (norm3At M G11_poly)
    (norm3At M G12_poly) (norm3At M G22_poly) M cs

def sosLC_aux (lW0 lW1 lW2 lW3 lW4 lD2 lG11 lG12 lG22 : ℕ) : List (List SosTerm3) → ℕ
  | [] => 0
  | ch :: cs =>
    max (sosL_aux lW0 lW1 lW2 lW3 lW4 lD2 lG11 lG12 lG22 ch)
        (sosLC_aux lW0 lW1 lW2 lW3 lW4 lD2 lG11 lG12 lG22 cs)

def sosLC (cN cD : ℤ) (cs : List (List SosTerm3)) : ℕ :=
  sosLC_aux
    (mlen3 (W_poly cN cD 0)) (mlen3 (W_poly cN cD 1))
    (mlen3 (W_poly cN cD 2)) (mlen3 (W_poly cN cD 3))
    (mlen3 (W_poly cN cD 4))
    (mlen3 Delta2_poly) (mlen3 G11_poly) (mlen3 G12_poly) (mlen3 G22_poly) cs

def sosLenC_aux (zW0 zW1 zW2 zW3 zW4 zD2 zG11 zG12 zG22 : ℕ) : List (List SosTerm3) → ℕ
  | [] => 0
  | ch :: cs =>
    max (sosLen_aux zW0 zW1 zW2 zW3 zW4 zD2 zG11 zG12 zG22 ch)
        (sosLenC_aux zW0 zW1 zW2 zW3 zW4 zD2 zG11 zG12 zG22 cs)

def sosLenC (cN cD : ℤ) (cs : List (List SosTerm3)) : ℕ :=
  sosLenC_aux
    (W_poly cN cD 0).length (W_poly cN cD 1).length
    (W_poly cN cD 2).length (W_poly cN cD 3).length
    (W_poly cN cD 4).length
    Delta2_poly.length G11_poly.length G12_poly.length G22_poly.length cs

lemma ev3_sosPolyC_nonneg {cN cD : ℤ} (hcD : 0 < cD) {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ (cN : ℝ) / (cD : ℝ))
    (hv1 : -1 ≤ v) (hv2 : v ≤ (cN : ℝ) / (cD : ℝ))
    (ht1 : -1 ≤ t) (ht2 : t ≤ (cN : ℝ) / (cD : ℝ))
    (hgram : 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) (cs : List (List SosTerm3)) :
    let e1 := u + v + t; let e2 := u * v + v * t + t * u; let e3 := u * v * t
    0 ≤ ev3 (sosPolyC cN cD cs) ((4 * e1 - 1) / 7) ((8 * e2 - 1) / 9) ((8 * e3 - 1) / 5) := by
  induction cs with
  | nil => simp [sosPolyC, ev3]
  | cons ch rest ih =>
    simp only [sosPolyC, ev3_add]
    exact add_nonneg (ev3_sosPoly_nonneg hcD hu1 hu2 hv1 hv2 ht1 ht2 hgram ch) ih

lemma evZ3_sosPolyC (cN cD Bx By Bz : ℤ) (cs : List (List SosTerm3)) :
    evZ3 Bx By Bz (sosPolyC cN cD cs) = sosZC cN cD Bx By Bz cs := by
  unfold sosZC
  induction cs with
  | nil => simp [sosPolyC, sosZC_aux, evZ3]
  | cons ch rest ih =>
    simp only [sosPolyC, sosZC_aux]
    have hcast : ((evZ3 Bx By Bz (add3 (sosPoly cN cD ch) (sosPolyC cN cD rest)) : ℤ) : ℝ) =
        ((evZ3 Bx By Bz (sosPoly cN cD ch) + evZ3 Bx By Bz (sosPolyC cN cD rest) : ℤ) : ℝ) := by
      simp only [cast_evZ3, ev3_add, Int.cast_add]
    have hadd : evZ3 Bx By Bz (add3 (sosPoly cN cD ch) (sosPolyC cN cD rest)) =
        evZ3 Bx By Bz (sosPoly cN cD ch) + evZ3 Bx By Bz (sosPolyC cN cD rest) := by
      exact_mod_cast hcast
    rw [hadd, evZ3_sosPoly, ih]; rfl

lemma norm3At_sosPolyC {M : ℤ} (hM : 0 ≤ M) (cN cD : ℤ) (cs : List (List SosTerm3)) :
    norm3At M (sosPolyC cN cD cs) ≤ sosNC cN cD M cs := by
  unfold sosNC
  induction cs with
  | nil => simp [sosPolyC, sosNC_aux, norm3At]
  | cons ch rest ih =>
    simp only [sosPolyC, sosNC_aux]
    exact (norm3At_add hM _ _).trans (add_le_add (norm3At_sosPoly hM cN cD ch) ih)

lemma mlen3_sosPolyC (cN cD : ℤ) (cs : List (List SosTerm3)) :
    mlen3 (sosPolyC cN cD cs) ≤ sosLC cN cD cs := by
  unfold sosLC
  induction cs with
  | nil => simp [sosPolyC, sosLC_aux, mlen3]
  | cons ch rest ih =>
    simp only [sosPolyC, sosLC_aux]
    exact (mlen3_add _ _).trans (max_le_max (mlen3_sosPoly cN cD ch) ih)

lemma length_sosPolyC (cN cD : ℤ) (cs : List (List SosTerm3)) :
    (sosPolyC cN cD cs).length ≤ sosLenC cN cD cs := by
  unfold sosLenC
  induction cs with
  | nil => simp [sosPolyC, sosLenC_aux]
  | cons ch rest ih =>
    simp only [sosPolyC, sosLenC_aux, length_add3]
    exact max_le_max (length_sosPoly cN cD ch) ih

/-- Pure-`Nat` sign-magnitude chunked SOS evaluator (`evN3` / `snAdd` / `snMul` / `snSq`). -/
def sosZN_aux (W0 W1 W2 W3 W4 D2 G11 G12 G22 : SN) (B Bn : ℕ) (z : SN) : List SosTerm3 → SN
  | [] => (false, 0)
  | t :: ts =>
    let w := match t.wIdx with
      | 0 => W0 | 1 => W1 | 2 => W2 | 3 => W3 | 4 => W4 | _ => (false, 0)
    let sq := match t.eType with
      | 1 => let pv := evN3 B Bn z t.p; snMulNat 1024 (snSq pv)
      | 2 => let pv := evN3 B Bn z t.p; snMul D2 (snSq pv)
      | 3 =>
        let pv := evN3 B Bn z t.p
        let qv := evN3 B Bn z t.q
        snAdd (snAdd (snMul G11 (snSq pv)) (snMulNat 2 (snMul G12 (snMul pv qv)))) (snMul G22 (snSq qv))
      | _ => (false, 0)
    snAdd (snMul w sq) (sosZN_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 B Bn z ts)

def sosZNC_aux (W0 W1 W2 W3 W4 D2 G11 G12 G22 : SN) (B Bn : ℕ) (z : SN) : List (List SosTerm3) → SN
  | [] => (false, 0)
  | ch :: cs =>
    snAdd (sosZN_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 B Bn z ch)
          (sosZNC_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 B Bn z cs)

def sosZNC (cN cD : ℤ) (B Bn : ℕ) (z : SN) (cs : List (List SosTerm3)) : SN :=
  sosZNC_aux
    (evN3 B Bn z (W_poly cN cD 0)) (evN3 B Bn z (W_poly cN cD 1))
    (evN3 B Bn z (W_poly cN cD 2)) (evN3 B Bn z (W_poly cN cD 3))
    (evN3 B Bn z (W_poly cN cD 4))
    (evN3 B Bn z Delta2_poly) (evN3 B Bn z G11_poly)
    (evN3 B Bn z G12_poly) (evN3 B Bn z G22_poly) B Bn z cs

lemma snToZ_sosZN_aux (W0 W1 W2 W3 W4 D2 G11 G12 G22 : SN) (B Bn : ℕ) (z : ℤ) (ts : List SosTerm3) :
    snToZ (sosZN_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 B Bn (snOfInt z) ts) =
    sosZ_aux (snToZ W0) (snToZ W1) (snToZ W2) (snToZ W3) (snToZ W4)
      (snToZ D2) (snToZ G11) (snToZ G12) (snToZ G22) (B : ℤ) (Bn : ℤ) z ts := by
  induction ts with
  | nil => rfl
  | cons tm rest ih =>
    rcases tm with ⟨w, e, p, q⟩
    simp only [sosZN_aux, sosZ_aux, snToZ_snAdd, snToZ_snMul, ih]
    congr 1
    have hw : snToZ (match w with | 0 => W0 | 1 => W1 | 2 => W2 | 3 => W3 | 4 => W4 | _ => (false, 0)) =
        (match w with | 0 => snToZ W0 | 1 => snToZ W1 | 2 => snToZ W2 | 3 => snToZ W3 | 4 => snToZ W4 | _ => 0) := by
      match w with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
    rw [hw]
    congr 1
    match e with
    | 1 => simp only [snToZ_snMulNat, snToZ_snSq, snToZ_evN3]; rfl
    | 2 => simp only [snToZ_snMul, snToZ_snSq, snToZ_evN3]
    | 3 => simp only [snToZ_snAdd, snToZ_snMul, snToZ_snMulNat, snToZ_snSq, snToZ_evN3]; rfl
    | 0 => rfl
    | _ + 4 => rfl

lemma snToZ_sosZNC (cN cD : ℤ) (B Bn : ℕ) (z : ℤ) (cs : List (List SosTerm3)) :
    snToZ (sosZNC cN cD B Bn (snOfInt z) cs) = sosZC cN cD (B : ℤ) (Bn : ℤ) z cs := by
  unfold sosZNC sosZC
  induction cs with
  | nil => rfl
  | cons ch rest ih =>
    simp only [sosZNC_aux, sosZC_aux, snToZ_snAdd, snToZ_sosZN_aux, snToZ_evN3, ih]

/-! ## Section 4: Real/Integer Evaluators for `F_int` & Check 1 (`Phi3_uvt_eq_e`) -/

def evalListZ (vs : List ℤ) (x : ℤ) : ℤ :=
  (vs.zipIdx.map fun p => p.1 * chebTZ x p.2).sum

lemma cast_evalListZ (vs : List ℤ) (x : ℤ) :
    ((evalListZ vs x : ℤ) : ℝ) = ∑ i : Fin vs.length, (vs.get i : ℝ) * chebT i.1 (x : ℝ) := by
  unfold evalListZ
  have haux : ∀ (l : List ℤ) (off : ℕ),
      (((l.zipIdx off).map fun p => p.1 * chebTZ x p.2).sum : ℝ) =
      ∑ i : Fin l.length, (l.get i : ℝ) * chebT (off + i.1) (x : ℝ) := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons a as ih =>
      intro off
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
        cast_chebTZ, Fin.sum_univ_succ, List.length_cons, List.get_eq_getElem,
        List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, add_zero, Fin.val_succ]
      rw [ih (off + 1)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.get_eq_getElem]
      rw [show off + 1 + i.1 = off + (i.1 + 1) by omega]
  simpa using haux vs 0

/-- Direct integer evaluation of `3 * DF^3 * ∑_f f.wt * symThreeKernel_f(u, v, t)`. -/
def symThreePolyZ (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℤ) : ℤ :=
  (F_int.map fun f =>
    let fu := evalListZ f.2.2 u
    let fv := evalListZ f.2.2 v
    let ft := evalListZ f.2.2 t
    f.2.1 * (QkZ u v t f.1 * fu * fv + QkZ u t v f.1 * fu * ft + QkZ v t u f.1 * fv * ft)).sum

/-- Direct integer evaluation of `DF^3 * ∑_f f.wt * diagKernel_f`. -/
def diagPolyZ (F_int : List (ℕ × ℤ × List ℤ)) : ℤ :=
  (F_int.map fun f =>
    if f.1 = 0 then
      let s := f.2.2.sum
      f.2.1 * s * s
    else 0).sum

/-- Direct integer evaluation of `DF^3 * ∑_f f.wt * twoEqualKernel_f(w)`. -/
def twoEqualPolyZ (F_int : List (ℕ × ℤ × List ℤ)) (w : ℤ) : ℤ :=
  (F_int.map fun f =>
    let fw := evalListZ f.2.2 w
    if f.1 = 0 then
      let f1 := f.2.2.sum
      f.2.1 * (fw * fw + 2 * f1 * fw)
    else
      f.2.1 * ((1 - w ^ 2) ^ f.1 * (fw * fw))).sum

/-- Real-valued version of `symThreePolyZ` (for arbitrary `u v t : ℝ`). -/
noncomputable def symThreePolyR (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℝ) : ℝ :=
  (F_int.map fun f =>
    let fu := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 u
    let fv := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 v
    let ft := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 t
    (f.2.1 : ℝ) * (Qk f.1 u v t * fu * fv + Qk f.1 u t v * fu * ft + Qk f.1 v t u * fv * ft)).sum

lemma cast_symThreePolyZ (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℤ) :
    ((symThreePolyZ F_int u v t : ℤ) : ℝ) = symThreePolyR F_int (u : ℝ) (v : ℝ) (t : ℝ) := by
  induction F_int with
  | nil => simp [symThreePolyZ, symThreePolyR]
  | cons f fs ih =>
    simp only [symThreePolyZ, symThreePolyR, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      cast_QkZ, cast_evalListZ] at ih ⊢
    rw [ih]

lemma symThreePolyR_swap12 (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℝ) :
    symThreePolyR F_int v u t = symThreePolyR F_int u v t := by
  induction F_int with
  | nil => rfl
  | cons f fs ih =>
    simp only [symThreePolyR, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Qk_symm f.1 v u t, Qk_symm f.1 v t u, Qk_symm f.1 u t v]; ring

lemma symThreePolyR_swap23 (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℝ) :
    symThreePolyR F_int u t v = symThreePolyR F_int u v t := by
  induction F_int with
  | nil => rfl
  | cons f fs ih =>
    simp only [symThreePolyR, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Qk_symm f.1 t v u]; ring

/-- Helper: check every nonzero monomial `(a, b, c)` of `p : P3` satisfies `a + b + c ≤ d`. -/
def totalDeg1Le (d : ℕ) : ℕ → P1 → Bool
  | _, [] => true
  | a, coeff :: ps => (decide (coeff = 0) || decide (a ≤ d)) && totalDeg1Le d (a + 1) ps

def totalDeg2Le (d : ℕ) : ℕ → P2 → Bool
  | _, [] => true
  | b, row :: ps => (decide (b ≤ d) && totalDeg1Le (d - b) 0 row || decide (row.all (· == 0)))
      && totalDeg2Le d (b + 1) ps

def totalDeg3Le (d : ℕ) : ℕ → P3 → Bool
  | _, [] => true
  | c, sl :: ps => (decide (c ≤ d) && totalDeg2Le (d - c) 0 sl || decide (sl.all (fun r => r.all (· == 0))))
      && totalDeg3Le d (c + 1) ps

/-- Univariate `Polynomial ℝ` in `u` for Chebyshev `T_n(u)`, degree `≤ n`. -/
noncomputable def chebPolyR : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * X * chebPolyR (n + 1) - chebPolyR n

lemma eval_chebPolyR (n : ℕ) (u : ℝ) : (chebPolyR n).eval u = chebT n u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebPolyR, chebT]
    | 1 => simp [chebPolyR, chebT]
    | m + 2 =>
      simp only [chebPolyR, chebT, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]

lemma natDegree_chebPolyR (n : ℕ) : (chebPolyR n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebPolyR]
    | 1 => simp [chebPolyR]
    | m + 2 =>
      simp only [chebPolyR]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (le_trans (ih m (by omega)) (by omega)))
      have h1 : (C (2 : ℝ) * X * chebPolyR (m + 1)).natDegree ≤
          (C (2 : ℝ) * X).natDegree + (chebPolyR (m + 1)).natDegree := natDegree_mul_le
      have h2 : (C (2 : ℝ) * X).natDegree ≤ 1 := by
        exact (natDegree_mul_le).trans (by simp)
      have h3 := ih (m + 1) (by omega)
      omega

/-- Univariate `Polynomial ℝ` in `u` for `Qk k u v t` (fixing `v, t`), degree `≤ k`. -/
noncomputable def QkPolyU (v t : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C t - C v * X
  | k + 2 => C 2 * (C t - C v * X) * QkPolyU v t (k + 1)
             - (1 - X ^ 2) * C (1 - v ^ 2) * QkPolyU v t k

lemma eval_QkPolyU (v t u : ℝ) (k : ℕ) : (QkPolyU v t k).eval u = Qk k u v t := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [QkPolyU, Qk]
    | 1 => simp [QkPolyU, Qk]; ring
    | m + 2 =>
      simp only [QkPolyU, Qk, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
      rw [ih (m + 1) (by omega), ih m (by omega)]; ring

lemma natDegree_QkPolyU (v t : ℝ) (k : ℕ) : (QkPolyU v t k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [QkPolyU]
    | 1 =>
      simp only [QkPolyU]
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_mul_le).trans (by simp)
    | m + 2 =>
      simp only [QkPolyU]
      have hd1 : (C t - C v * X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
      have hd2 : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := (natDegree_mul_le (p := C 2 * (C t - C v * X)) (q := QkPolyU v t (m + 1)))
        have := (natDegree_mul_le (p := C (2 : ℝ)) (q := C t - C v * X))
        have := ih (m + 1) (by omega)
        simp only [natDegree_C, zero_add] at *
        omega
      · have := (natDegree_mul_le (p := (1 - X ^ 2) * C (1 - v ^ 2)) (q := QkPolyU v t m))
        have := (natDegree_mul_le (p := 1 - X ^ 2) (q := C (1 - v ^ 2)))
        have := ih m (by omega)
        simp only [natDegree_C, add_zero] at *
        omega

/-- Univariate `Polynomial ℝ` in `u` for `Qk k v t u` (fixing `v, t`), degree `≤ k`. -/
noncomputable def QkPolyT (v t : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X - C (v * t)
  | k + 2 => C 2 * (X - C (v * t)) * QkPolyT v t (k + 1)
             - C ((1 - v ^ 2) * (1 - t ^ 2)) * QkPolyT v t k

lemma eval_QkPolyT (v t u : ℝ) (k : ℕ) : (QkPolyT v t k).eval u = Qk k v t u := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [QkPolyT, Qk]
    | 1 => simp [QkPolyT, Qk]
    | m + 2 =>
      simp only [QkPolyT, Qk, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]

lemma natDegree_QkPolyT (v t : ℝ) (k : ℕ) : (QkPolyT v t k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [QkPolyT]
    | 1 =>
      simp only [QkPolyT]
      exact (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_X, le_refl]) (by simp only [natDegree_C, zero_le]))
    | m + 2 =>
      simp only [QkPolyT]
      have hd1 : (X - C (v * t)).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_X, le_refl]) (by simp only [natDegree_C, zero_le]))
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := natDegree_mul_le (p := C 2 * (X - C (v * t))) (q := QkPolyT v t (m + 1))
        have := natDegree_mul_le (p := C (2 : ℝ)) (q := X - C (v * t))
        have := ih (m + 1) (by omega)
        simp only [natDegree_C, zero_add] at *
        omega
      · have := natDegree_mul_le (p := C ((1 - v ^ 2) * (1 - t ^ 2))) (q := QkPolyT v t m)
        have := ih m (by omega)
        simp only [natDegree_C, zero_add] at *
        omega

/-- Univariate `Polynomial ℝ` in `u` for `symThreePolyR F_int u v t`, degree `≤ d`. -/
noncomputable def symThreePolyU (F_int : List (ℕ × ℤ × List ℤ)) (v t : ℝ) : Polynomial ℝ :=
  (F_int.map fun f =>
    let fuP : Polynomial ℝ := ∑ i : Fin f.2.2.length, C (f.2.2.get i : ℝ) * chebPolyR i.1
    let fv : ℝ := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 v
    let ft : ℝ := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 t
    C (f.2.1 : ℝ) * (QkPolyU v t f.1 * fuP * C fv + QkPolyU t v f.1 * fuP * C ft
      + QkPolyT v t f.1 * C (fv * ft))).sum

lemma eval_symThreePolyU (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℝ) :
    (symThreePolyU F_int v t).eval u = symThreePolyR F_int u v t := by
  induction F_int with
  | nil => simp [symThreePolyU, symThreePolyR]
  | cons f fs ih =>
    have hfu : (∑ i : Fin f.2.2.length, C (f.2.2.get i : ℝ) * chebPolyR i.1).eval u =
        ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 u := by
      rw [← coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_chebPolyR]
    simp only [symThreePolyU, symThreePolyR, List.map_cons, List.sum_cons, eval_add, eval_mul,
      eval_C, eval_QkPolyU, eval_QkPolyT] at ih ⊢
    rw [hfu, ih]; ring

lemma natDegree_symThreePolyU {d : ℕ} (F_int : List (ℕ × ℤ × List ℤ))
    (hdeg : ∀ f ∈ F_int, f.1 ≤ d ∧ f.1 + f.2.2.length ≤ d + 1) (v t : ℝ) :
    (symThreePolyU F_int v t).natDegree ≤ d := by
  induction F_int with
  | nil => simp [symThreePolyU]
  | cons f fs ih =>
    simp only [symThreePolyU, List.map_cons, List.sum_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ (ih fun g hg => hdeg g (by simp [hg])))
    obtain ⟨hfk, hf⟩ := hdeg f (by simp)
    set fuP : Polynomial ℝ := ∑ i : Fin f.2.2.length, C (f.2.2.get i : ℝ) * chebPolyR i.1
    have hfu_le : fuP.natDegree ≤ d - f.1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      have h1 := natDegree_mul_le (p := C (f.2.2.get i : ℝ)) (q := chebPolyR i.1)
      have h2 := natDegree_chebPolyR i.1
      simp only [natDegree_C, zero_add] at h1
      have hi : i.1 < f.2.2.length := i.2
      omega
    have hq1 := natDegree_QkPolyU v t f.1
    have hq2 := natDegree_QkPolyU t v f.1
    have hq3 := natDegree_QkPolyT v t f.1
    have hterm1 : (QkPolyU v t f.1 * fuP * C (∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 v)).natDegree ≤ d := by
      refine (natDegree_mul_le).trans ?_
      simp only [natDegree_C, add_zero]
      have b := natDegree_mul_le (p := QkPolyU v t f.1) (q := fuP); omega
    have hterm2 : (QkPolyU t v f.1 * fuP * C (∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 t)).natDegree ≤ d := by
      refine (natDegree_mul_le).trans ?_
      simp only [natDegree_C, add_zero]
      have b := natDegree_mul_le (p := QkPolyU t v f.1) (q := fuP); omega
    have hterm3 : (QkPolyT v t f.1 * C ((∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 v) *
        (∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 t))).natDegree ≤ d := by
      refine (natDegree_mul_le).trans ?_
      simp only [natDegree_C, add_zero]; omega
    refine (natDegree_mul_le).trans ?_
    simp only [natDegree_C, zero_add]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hterm1 hterm2)) hterm3)

/-- Univariate `Polynomial ℝ` in `u` for `ev3 p (u+v+t) (u*v+v*t+t*u) (u*v*t)`, degree `≤ d` when `totalDeg3Le d 0 p`. -/
noncomputable def e123Poly1U (v t : ℝ) : P1 → Polynomial ℝ
  | [] => 0
  | a :: ps => C (a : ℝ) + (X + C (v + t)) * e123Poly1U v t ps

noncomputable def e123Poly2U (v t : ℝ) : P2 → Polynomial ℝ
  | [] => 0
  | r :: ps => e123Poly1U v t r + (C (v + t) * X + C (v * t)) * e123Poly2U v t ps

noncomputable def e123Poly3U (v t : ℝ) : P3 → Polynomial ℝ
  | [] => 0
  | s :: ps => e123Poly2U v t s + (C (v * t) * X) * e123Poly3U v t ps

lemma eval_e123Poly3U (v t u : ℝ) (p : P3) :
    (e123Poly3U v t p).eval u = ev3 p (u + v + t) (u * v + v * t + t * u) (u * v * t) := by
  have h1 : ∀ r : P1, (e123Poly1U v t r).eval u = ev1 r (u + v + t) := by
    intro r; induction r with
    | nil => simp [e123Poly1U, ev1]
    | cons a ps ih => simp only [e123Poly1U, ev1, eval_add, eval_C, eval_mul, eval_X, ih]; ring
  have h2 : ∀ s : P2, (e123Poly2U v t s).eval u = ev2 s (u + v + t) (u * v + v * t + t * u) := by
    intro s; induction s with
    | nil => simp [e123Poly2U, ev2]
    | cons r ps ih => simp only [e123Poly2U, ev2, eval_add, eval_mul, eval_C, eval_X, h1, ih]; ring
  induction p with
  | nil => simp [e123Poly3U, ev3]
  | cons s ps ih => simp only [e123Poly3U, ev3, eval_add, eval_mul, eval_C, eval_X, h2, ih]; ring

lemma natDegree_e123Poly3U {d : ℕ} (v t : ℝ) (p : P3) (hd : totalDeg3Le d 0 p = true) :
    (e123Poly3U v t p).natDegree ≤ d := by
  have hdeg_lin1 : (X + C (v + t)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_X, le_refl]) (by simp only [natDegree_C, zero_le]))
  have hdeg_lin2 : (C (v + t) * X + C (v * t)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp only [natDegree_C, natDegree_X, zero_add, le_refl]))
      (by simp only [natDegree_C, zero_le]))
  have hdeg_lin3 : (C (v * t) * X).natDegree ≤ 1 :=
    (natDegree_mul_le).trans (by simp only [natDegree_C, natDegree_X, zero_add, le_refl])
  have h1 : ∀ (k : ℕ) (r : P1), (∀ a, totalDeg1Le k a r = true → (e123Poly1U v t r).natDegree + a ≤ k ∨ e123Poly1U v t r = 0) := by
    intro k r
    induction r with
    | nil => intro a _; right; rfl
    | cons coeff ps ih =>
      intro a h
      simp only [totalDeg1Le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hps := ih (a + 1) h.2
      simp only [e123Poly1U]
      rcases h.1 with hc0 | hale
      · subst hc0
        simp only [Int.cast_zero, map_zero, zero_add]
        rcases hps with hp | hp
        · by_cases hzero : (X + C (v + t)) * e123Poly1U v t ps = 0
          · right; exact hzero
          · left
            have hm := natDegree_mul_le (p := X + C (v + t)) (q := e123Poly1U v t ps)
            omega
        · right; rw [hp, mul_zero]
      · left
        have hm := natDegree_mul_le (p := X + C (v + t)) (q := e123Poly1U v t ps)
        rcases hps with hp | hp
        · have ha := natDegree_add_le (C (coeff : ℝ)) ((X + C (v + t)) * e123Poly1U v t ps)
          simp only [natDegree_C] at ha; omega
        · rw [hp, mul_zero, add_zero, natDegree_C]; omega
  have h1_zero : ∀ r : P1, r.all (· == 0) = true → e123Poly1U v t r = 0 := by
    intro r
    induction r with
    | nil => intro _; rfl
    | cons c ps ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp [e123Poly1U, h.1, ih h.2]
  have h2 : ∀ (k : ℕ) (s : P2) (b : ℕ), totalDeg2Le k b s = true →
      (e123Poly2U v t s).natDegree + b ≤ k ∨ e123Poly2U v t s = 0 := by
    intro k s
    induction s with
    | nil => intro b _; right; rfl
    | cons r ps ih =>
      intro b h
      simp only [totalDeg2Le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hps := ih (b + 1) h.2
      simp only [e123Poly2U]
      rcases h.1 with ⟨hble, hr⟩ | hrz
      · have hr1 := h1 (k - b) r 0 hr
        have htail : ((C (v + t) * X + C (v * t)) * e123Poly2U v t ps).natDegree + b ≤ k ∨
            (C (v + t) * X + C (v * t)) * e123Poly2U v t ps = 0 := by
          rcases hps with hp | hp
          · left; have hm := natDegree_mul_le (p := C (v + t) * X + C (v * t)) (q := e123Poly2U v t ps); omega
          · right; rw [hp, mul_zero]
        rcases hr1 with hr_d | hr_0 <;> rcases htail with ht_d | ht_0
        · left; have := natDegree_add_le (e123Poly1U v t r) ((C (v + t) * X + C (v * t)) * e123Poly2U v t ps); omega
        · left; rw [ht_0, add_zero]; omega
        · left; rw [hr_0, zero_add]; omega
        · right; rw [hr_0, ht_0, add_zero]
      · rw [h1_zero r hrz, zero_add]
        rcases hps with hp | hp
        · left; have hm := natDegree_mul_le (p := C (v + t) * X + C (v * t)) (q := e123Poly2U v t ps); omega
        · right; rw [hp, mul_zero]
  have h2_zero : ∀ s : P2, s.all (fun r => r.all (· == 0)) = true → e123Poly2U v t s = 0 := by
    intro s
    induction s with
    | nil => intro _; rfl
    | cons r ps ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true] at h
      simp [e123Poly2U, h1_zero r h.1, ih h.2]
  have h3 : ∀ (s : P3) (c : ℕ), totalDeg3Le d c s = true →
      (e123Poly3U v t s).natDegree + c ≤ d ∨ e123Poly3U v t s = 0 := by
    intro s
    induction s with
    | nil => intro c _; right; rfl
    | cons sl ps ih =>
      intro c h
      simp only [totalDeg3Le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hps := ih (c + 1) h.2
      simp only [e123Poly3U]
      rcases h.1 with ⟨hcle, hsl⟩ | hslz
      · have hs1 := h2 (d - c) sl 0 hsl
        have htail : ((C (v * t) * X) * e123Poly3U v t ps).natDegree + c ≤ d ∨
            (C (v * t) * X) * e123Poly3U v t ps = 0 := by
          rcases hps with hp | hp
          · left; have hm := natDegree_mul_le (p := C (v * t) * X) (q := e123Poly3U v t ps); omega
          · right; rw [hp, mul_zero]
        rcases hs1 with hs_d | hs_0 <;> rcases htail with ht_d | ht_0
        · left; have := natDegree_add_le (e123Poly2U v t sl) ((C (v * t) * X) * e123Poly3U v t ps); omega
        · left; rw [ht_0, add_zero]; omega
        · left; rw [hs_0, zero_add]; omega
        · right; rw [hs_0, ht_0, add_zero]
      · rw [h2_zero sl hslz, zero_add]
        rcases hps with hp | hp
        · left; have hm := natDegree_mul_le (p := C (v * t) * X) (q := e123Poly3U v t ps); omega
        · right; rw [hp, mul_zero]
  rcases h3 p 0 hd with h | h
  · omega
  · rw [h, natDegree_zero]; omega

/-- Standard list of `d + 1` distinct small integers `[-d/2, ..., d - d/2]`. -/
def symGrid (d : ℕ) : List ℤ :=
  (List.range (d + 1)).map (fun (i : ℕ) => Int.ofNat i - Int.ofNat (d / 2))

lemma symGrid_length (d : ℕ) : (symGrid d).length = d + 1 := by
  simp [symGrid]

lemma symGrid_nodup (d : ℕ) : (symGrid d).Nodup := by
  unfold symGrid
  refine List.nodup_range.map ?_
  intro a b h
  simp only [Int.ofNat_eq_natCast] at h
  omega

lemma symGrid_bounds (d : ℕ) : ∀ u ∈ symGrid d, -(Int.ofNat (d / 2)) ≤ u ∧ u ≤ Int.ofNat d - Int.ofNat (d / 2) := by
  intro u hu
  simp only [symGrid, List.mem_map, List.mem_range] at hu
  rcases hu with ⟨i, hi, rfl⟩
  simp only [Int.ofNat_eq_natCast]; omega

/-- Metadata check for Check 1 (`F_int` nonnegativity/degree & `Phi3_e` total degree). -/
def checkPhi3UvtMeta (d : ℕ) (F_int : List (ℕ × ℤ × List ℤ)) (Phi3_e : P3) : Bool :=
  F_int.all (fun f => decide (0 ≤ f.2.1) && decide (f.1 ≤ d) && decide (f.1 + f.2.2.length ≤ d + 1)) &&
  totalDeg3Le d 0 Phi3_e

/-- Single `u`-slice check for Check 1 (checks all `v, t ∈ symGrid d` with `u ≤ v ≤ t`). -/
def evalListSN_go (x2 : SN) : List ℤ → SN → SN → SN → SN
  | [], _, _, acc => acc
  | c :: cs, a, b, acc =>
    evalListSN_go x2 cs b (snSub (snMul x2 b) a) (snAdd acc (snMul (snOfInt c) a))

def evalListSN (vs : List ℤ) (x : SN) : SN :=
  evalListSN_go (snMulNat 2 x) vs (false, 1) x (false, 0)

lemma snToZ_evalListSN_go (x : ℤ) : ∀ (l : List ℤ) (off : ℕ) (a b acc : SN),
    snToZ a = chebTZ x off → snToZ b = chebTZ x (off + 1) →
    snToZ (evalListSN_go (snMulNat 2 (snOfInt x)) l a b acc) =
    snToZ acc + ((l.zipIdx off).map fun p => p.1 * chebTZ x p.2).sum
  | [], _, _, _, _, _, _ => by simp [evalListSN_go]
  | c :: cs, off, a, b, acc, ha, hb => by
    simp only [evalListSN_go, List.zipIdx_cons, List.map_cons, List.sum_cons]
    have hnext : snToZ (snSub (snMul (snMulNat 2 (snOfInt x)) b) a) = chebTZ x (off + 2) := by
      simp only [snToZ_snSub, snToZ_snMul, snToZ_snMulNat, snToZ_snOfInt, Nat.cast_ofNat, ha, hb]
      have h1 : ((2 * x * chebTZ x (off + 1) - chebTZ x off : ℤ) : ℝ) = ((chebTZ x (off + 2) : ℤ) : ℝ) := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, cast_chebTZ, chebT]
      exact_mod_cast h1
    rw [snToZ_evalListSN_go x cs (off + 1) b _ _ hb hnext]
    simp only [snToZ_snAdd, snToZ_snMul, snToZ_snOfInt, ha]
    ring

lemma snToZ_evalListSN (vs : List ℤ) (x : ℤ) :
    snToZ (evalListSN vs (snOfInt x)) = evalListZ vs x := by
  unfold evalListSN evalListZ
  have h0 : snToZ (false, 1) = chebTZ x 0 := by rfl
  have h1 : snToZ (snOfInt x) = chebTZ x 1 := by simp [snToZ_snOfInt, chebTZ, chebTZ_go]
  simpa [snToZ_zero] using snToZ_evalListSN_go x vs 0 (false, 1) (snOfInt x) (false, 0) h0 h1

/-- Pure-`Nat` sign-magnitude evaluator for `symThreePolyZ`. -/
def symThreePolySN_aux (uN vN tN : SN) : List (ℕ × ℤ × List ℤ) → SN → SN
  | [], acc => acc
  | f :: fs, acc =>
    let fu := evalListSN f.2.2 uN
    let fv := evalListSN f.2.2 vN
    let ft := evalListSN f.2.2 tN
    let term := snMul (snOfInt f.2.1)
      (snAdd (snAdd (snMul (snMul (QkSN uN vN tN f.1) fu) fv)
                    (snMul (snMul (QkSN uN tN vN f.1) fu) ft))
             (snMul (snMul (QkSN vN tN uN f.1) fv) ft))
    symThreePolySN_aux uN vN tN fs (snAdd acc term)

def symThreePolySN (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℤ) : SN :=
  symThreePolySN_aux (snOfInt u) (snOfInt v) (snOfInt t) F_int (false, 0)

lemma snToZ_symThreePolySN_aux (u v t : ℤ) : ∀ (F : List (ℕ × ℤ × List ℤ)) (acc : SN),
    snToZ (symThreePolySN_aux (snOfInt u) (snOfInt v) (snOfInt t) F acc) =
    snToZ acc + symThreePolyZ F u v t
  | [], acc => by simp [symThreePolySN_aux, symThreePolyZ]
  | f :: fs, acc => by
    simp only [symThreePolySN_aux]
    rw [snToZ_symThreePolySN_aux u v t fs]
    simp only [symThreePolyZ, List.map_cons, List.sum_cons,
      snToZ_snAdd, snToZ_snMul, snToZ_snOfInt, snToZ_QkSN, snToZ_evalListSN]
    ring

lemma snToZ_symThreePolySN (F_int : List (ℕ × ℤ × List ℤ)) (u v t : ℤ) :
    snToZ (symThreePolySN F_int u v t) = symThreePolyZ F_int u v t := by
  simpa [symThreePolySN, snToZ_zero] using snToZ_symThreePolySN_aux u v t F_int (false, 0)

def checkPhi3UvtRow (d : ℕ) (F_int : List (ℕ × ℤ × List ℤ)) (Phi3_e : P3) (u v : ℤ) : Bool :=
  (symGrid d).all fun t =>
    if v ≤ t then
      snEq (symThreePolySN F_int u v t)
           (evSN3 (snOfInt (u + v + t)) (snOfInt (u * v + v * t + t * u)) (snOfInt (u * v * t)) Phi3_e)
    else true

def checkPhi3UvtSlice (d : ℕ) (F_int : List (ℕ × ℤ × List ℤ)) (Phi3_e : P3) (u : ℤ) : Bool :=
  (symGrid d).all fun v =>
    if u ≤ v then checkPhi3UvtRow d F_int Phi3_e u v else true

lemma checkPhi3UvtSlice_of_rows {d : ℕ} {F_int : List (ℕ × ℤ × List ℤ)} {Phi3_e : P3} {u : ℤ}
    (h : ∀ v ∈ symGrid d, u ≤ v → checkPhi3UvtRow d F_int Phi3_e u v = true) :
    checkPhi3UvtSlice d F_int Phi3_e u = true := by
  unfold checkPhi3UvtSlice
  refine List.all_eq_true.mpr fun v hv => ?_
  split_ifs with huv
  · exact h v hv huv
  · rfl

/-- Check 1: verify `symThreePolyZ F_int u v t == evZ3 e1 e2 e3 Phi3_e` on all `u ≤ v ≤ t` in `symGrid d`. -/
def checkPhi3Uvt (d : ℕ) (F_int : List (ℕ × ℤ × List ℤ)) (Phi3_e : P3) : Bool :=
  checkPhi3UvtMeta d F_int Phi3_e &&
  (symGrid d).all (checkPhi3UvtSlice d F_int Phi3_e)

lemma checkPhi3Uvt_of_parts {d : ℕ} {F_int : List (ℕ × ℤ × List ℤ)} {Phi3_e : P3}
    (hmeta : checkPhi3UvtMeta d F_int Phi3_e = true)
    (hslices : ∀ u ∈ symGrid d, checkPhi3UvtSlice d F_int Phi3_e u = true) :
    checkPhi3Uvt d F_int Phi3_e = true := by
  unfold checkPhi3Uvt
  exact Bool.and_eq_true_iff.mpr ⟨hmeta, List.all_eq_true.mpr hslices⟩

lemma checkPhi3Uvt_sound {d : ℕ} {F_int : List (ℕ × ℤ × List ℤ)} {Phi3_e : P3}
    (h : checkPhi3Uvt d F_int Phi3_e = true) (u v t : ℝ) :
    symThreePolyR F_int u v t = ev3 Phi3_e (u + v + t) (u * v + v * t + t * u) (u * v * t) := by
  simp only [checkPhi3Uvt, checkPhi3UvtMeta, Bool.and_eq_true] at h
  obtain ⟨⟨hF, hdegE⟩, hgrid⟩ := h
  have hFdeg : ∀ f ∈ F_int, f.1 ≤ d ∧ f.1 + f.2.2.length ≤ d + 1 := by
    intro f hf
    have := List.all_eq_true.mp hF f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2⟩
  -- First prove equality on ALL `(a, b, c) ∈ symGrid d × symGrid d × symGrid d` using S₃ symmetry!
  have hord : ∀ a b c : ℤ, a ∈ symGrid d → b ∈ symGrid d → c ∈ symGrid d → a ≤ b → b ≤ c →
      symThreePolyR F_int (a : ℝ) (b : ℝ) (c : ℝ) =
      ev3 Phi3_e ((a : ℝ) + b + c) ((a : ℝ) * b + b * c + c * a) ((a : ℝ) * b * c) := by
    intro a b c ha hb hc hab hbc
    have h1 := List.all_eq_true.mp hgrid a ha
    have h2 := List.all_eq_true.mp h1 b hb
    rw [ite_eq_left_iff.mpr (fun hn => absurd hab hn)] at h2
    unfold checkPhi3UvtRow at h2
    have h3 := List.all_eq_true.mp h2 c hc
    rw [ite_eq_left_iff.mpr (fun hn => absurd hbc hn)] at h3
    have h3z := snEq_eq_true h3
    rw [snToZ_symThreePolySN, snToZ_evSN3, snToZ_snOfInt, snToZ_snOfInt, snToZ_snOfInt] at h3z
    have hcast := congrArg (Int.cast : ℤ → ℝ) h3z
    rw [cast_symThreePolyZ, cast_evZ3] at hcast
    push_cast at hcast
    exact hcast
  have hall_int : ∀ a b c : ℤ, a ∈ symGrid d → b ∈ symGrid d → c ∈ symGrid d →
      symThreePolyR F_int (a : ℝ) (b : ℝ) (c : ℝ) =
      ev3 Phi3_e ((a : ℝ) + b + c) ((a : ℝ) * b + b * c + c * a) ((a : ℝ) * b * c) := by
    intro a b c ha hb hc
    have hsym_ev : ∀ x y z : ℝ,
        ev3 Phi3_e (x + y + z) (x * y + y * z + z * x) (x * y * z) =
        ev3 Phi3_e (y + x + z) (y * x + x * z + z * y) (y * x * z) ∧
        ev3 Phi3_e (x + y + z) (x * y + y * z + z * x) (x * y * z) =
        ev3 Phi3_e (x + z + y) (x * z + z * y + y * x) (x * z * y) := by
      intro x y z; constructor <;> (congr 1 <;> ring)
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact hord a b c ha hb hc hab hbc
      · rcases le_total a c with hac | hca
        · rw [← symThreePolyR_swap23, (hsym_ev a b c).2]; exact hord a c b ha hc hb hac hcb
        · rw [← symThreePolyR_swap23, ← symThreePolyR_swap12, (hsym_ev a b c).2, (hsym_ev a c b).1]
          exact hord c a b hc ha hb hca hab
    · rcases le_total a c with hac | hca
      · rw [← symThreePolyR_swap12, (hsym_ev a b c).1]; exact hord b a c hb ha hc hba hac
      · rcases le_total b c with hbc | hcb
        · rw [← symThreePolyR_swap12, ← symThreePolyR_swap23, (hsym_ev a b c).1, (hsym_ev b a c).2]
          exact hord b c a hb hc ha hbc hca
        · rw [← symThreePolyR_swap12, ← symThreePolyR_swap23, ← symThreePolyR_swap12,
              (hsym_ev a b c).1, (hsym_ev b a c).2, (hsym_ev b c a).1]
          exact hord c b a hc hb ha hcb hba
  -- Helper: lift equality on `symGrid d` in the 1st coordinate to all `ℝ`!
  have hlift : ∀ (y z : ℝ),
      (∀ a ∈ symGrid d, symThreePolyR F_int (a : ℝ) y z =
        ev3 Phi3_e ((a : ℝ) + y + z) ((a : ℝ) * y + y * z + z * a) ((a : ℝ) * y * z)) →
      ∀ x : ℝ, symThreePolyR F_int x y z =
        ev3 Phi3_e (x + y + z) (x * y + y * z + z * x) (x * y * z) := by
    intro y z hpts x
    set P : Polynomial ℝ := symThreePolyU F_int y z - e123Poly3U y z Phi3_e
    have hP0 : P = 0 := by
      refine poly_eq_zero_of_eval_int_list P (symGrid d) (symGrid_nodup d) ?_ ?_
      · intro _
        rw [symGrid_length]
        have hd1 := natDegree_symThreePolyU F_int hFdeg y z
        have hd2 := natDegree_e123Poly3U y z Phi3_e hdegE
        have := natDegree_sub_le (symThreePolyU F_int y z) (e123Poly3U y z Phi3_e)
        dsimp only [P]
        omega
      · intro a ha
        simp only [P, eval_sub, eval_symThreePolyU, eval_e123Poly3U]
        linarith [hpts a ha]
    have hx := congrArg (Polynomial.eval x) hP0
    simp only [P, eval_sub, eval_zero, eval_symThreePolyU, eval_e123Poly3U] at hx
    linarith
  -- Apply `hlift` 3 times (using symmetry to swap each coordinate to the 1st position)!
  have step1 : ∀ (x : ℝ) (b c : ℤ), b ∈ symGrid d → c ∈ symGrid d →
      symThreePolyR F_int x (b : ℝ) (c : ℝ) =
      ev3 Phi3_e (x + b + c) (x * b + b * c + c * x) (x * b * c) :=
    fun x b c hb hc => hlift b c (fun a ha => hall_int a b c ha hb hc) x
  have step2 : ∀ (x y : ℝ) (c : ℤ), c ∈ symGrid d →
      symThreePolyR F_int x y (c : ℝ) =
      ev3 Phi3_e (x + y + c) (x * y + y * c + c * x) (x * y * c) := by
    intro x y c hc
    have hsw := hlift x c (fun b hb => by
      rw [symThreePolyR_swap12]
      have := step1 x b c hb hc
      convert this using 1; congr 1 <;> ring) y
    rw [symThreePolyR_swap12] at hsw
    convert hsw using 1; congr 1 <;> ring
  have step3 : symThreePolyR F_int t u v =
      ev3 Phi3_e (t + u + v) (t * u + u * v + v * t) (t * u * v) :=
    hlift u v (fun c hc => by
      have h1 : symThreePolyR F_int (c : ℝ) u v = symThreePolyR F_int u v (c : ℝ) := by
        rw [symThreePolyR_swap12 F_int u (c : ℝ) v, symThreePolyR_swap23 F_int u (c : ℝ) v]
      rw [h1, step2 u v c hc]
      congr 1 <;> ring) t
  have hfin : symThreePolyR F_int u v t = symThreePolyR F_int t u v := by
    rw [symThreePolyR_swap12 F_int u t v, symThreePolyR_swap23 F_int u v t]
  rw [hfin, step3]
  congr 1 <;> ring

/-! ## Section 5: Check 2 (`Phi3_e_eq_xyz`) & Check 3 (`TriSOS`) -/

/-- Exact symbolic `P3` expansion of `8^d * ev3 p ((1+7X)/4) ((1+9Y)/8) ((1+5Z)/8)`
    (used only in the soundness proof, NEVER reduced in the kernel!). -/
def pow3 (p : P3) : ℕ → P3
  | 0 => [[[1]]]
  | n + 1 => mul3 p (pow3 p n)

lemma ev3_pow3 (p : P3) (n : ℕ) (x y z : ℝ) : ev3 (pow3 p n) x y z = (ev3 p x y z) ^ n := by
  induction n with
  | zero => simp [pow3, ev3, ev2, ev1]
  | succ n ih => simp only [pow3, ev3_mul, ih, pow_succ']

lemma norm3At_pow3 {M : ℤ} (hM : 0 ≤ M) (p : P3) (n : ℕ) :
    norm3At M (pow3 p n) ≤ (norm3At M p) ^ n := by
  induction n with
  | zero => simp [pow3, norm3At, norm2, norm1]
  | succ n ih =>
    simp only [pow3, pow_succ']
    exact (norm3At_mul hM p (pow3 p n)).trans (mul_le_mul_of_nonneg_left ih (norm3At_nonneg hM p))

lemma mlen3_pow3 (p : P3) (n : ℕ) : mlen3 (pow3 p n) ≤ n * mlen3 p + 1 := by
  induction n with
  | zero => simp [pow3, mlen3, mlen2]
  | succ n ih =>
    simp only [pow3]
    have := mlen3_mul p (pow3 p n)
    nlinarith

lemma length_pow3 (p : P3) (n : ℕ) : (pow3 p n).length ≤ n * p.length + 1 := by
  induction n with
  | zero => simp [pow3]
  | succ n ih =>
    simp only [pow3]
    have := length_mul3 p (pow3 p n)
    nlinarith

def eBoxPoly1 (d b c : ℕ) : ℕ → P1 → P3
  | _, [] => []
  | a, coeff :: ps =>
    add3 (smul3 (coeff * (2 : ℤ) ^ (3 * d - 2 * a - 3 * b - 3 * c))
          (mul3 (pow3 E1_4 a) (mul3 (pow3 E2_8 b) (pow3 E3_8 c))))
         (eBoxPoly1 d b c (a + 1) ps)

def eBoxPoly2 (d c : ℕ) : ℕ → P2 → P3
  | _, [] => []
  | b, r :: ps => add3 (eBoxPoly1 d b c 0 r) (eBoxPoly2 d c (b + 1) ps)

def eBoxPoly3 (d : ℕ) : ℕ → P3 → P3
  | _, [] => []
  | c, s :: ps => add3 (eBoxPoly2 d c 0 s) (eBoxPoly3 d (c + 1) ps)

/-- Direct packed integer evaluation of `eBoxPoly3 d 0 p` at `(Bx, By, Bz)`! -/
def eBoxZ1 (d b c : ℕ) (e1v e2p e3p : ℤ) : ℕ → ℤ → P1 → ℤ
  | _, _, [] => 0
  | a, e1p, coeff :: ps =>
    coeff * (2 : ℤ) ^ (3 * d - 2 * a - 3 * b - 3 * c) * e1p * e2p * e3p
    + eBoxZ1 d b c e1v e2p e3p (a + 1) (e1p * e1v) ps

def eBoxZ2 (d c : ℕ) (e1v e2v e3p : ℤ) : ℕ → ℤ → P2 → ℤ
  | _, _, [] => 0
  | b, e2p, r :: ps =>
    eBoxZ1 d b c e1v e2p e3p 0 1 r + eBoxZ2 d c e1v e2v e3p (b + 1) (e2p * e2v) ps

def eBoxZ3 (d : ℕ) (Bx By Bz : ℤ) : ℕ → ℤ → P3 → ℤ
  | _, _, [] => 0
  | c, e3p, s :: ps =>
    eBoxZ2 d c (1 + 7 * Bx) (1 + 9 * By) e3p 0 1 s
    + eBoxZ3 d Bx By Bz (c + 1) (e3p * (1 + 5 * Bz)) ps

def eBoxN1 (d b c : ℕ) (nE1 nE2p nE3p : ℤ) : ℕ → ℤ → P1 → ℤ
  | _, _, [] => 0
  | a, nE1p, coeff :: ps =>
    |coeff| * (2 : ℤ) ^ (3 * d - 2 * a - 3 * b - 3 * c) * nE1p * nE2p * nE3p
    + eBoxN1 d b c nE1 nE2p nE3p (a + 1) (nE1p * nE1) ps

def eBoxN2 (d c : ℕ) (nE1 nE2 nE3p : ℤ) : ℕ → ℤ → P2 → ℤ
  | _, _, [] => 0
  | b, nE2p, r :: ps =>
    eBoxN1 d b c nE1 nE2p nE3p 0 1 r + eBoxN2 d c nE1 nE2 nE3p (b + 1) (nE2p * nE2) ps

def eBoxN3 (d : ℕ) (M : ℤ) : ℕ → ℤ → P3 → ℤ
  | _, _, [] => 0
  | c, nE3p, s :: ps =>
    eBoxN2 d c 8 10 nE3p 0 1 s + eBoxN3 d M (c + 1) (nE3p * (1 + 5 * M)) ps

lemma ev3_eBoxPoly3 {d : ℕ} (p : P3) (hd : totalDeg3Le d 0 p = true) (X Y Z : ℝ) :
    ev3 (eBoxPoly3 d 0 p) X Y Z =
    (8 : ℝ) ^ d * ev3 p ((1 + 7 * X) / 4) ((1 + 9 * Y) / 8) ((1 + 5 * Z) / 8) := by
  have hpow2 : ∀ a b c : ℕ, a + b + c ≤ d →
      ((2 : ℝ) ^ (3 * d - 2 * a - 3 * b - 3 * c)) * (1 + 7 * X) ^ a * (1 + 9 * Y) ^ b * (1 + 5 * Z) ^ c =
      (8 : ℝ) ^ d * ((1 + 7 * X) / 4) ^ a * ((1 + 9 * Y) / 8) ^ b * ((1 + 5 * Z) / 8) ^ c := by
    intro a b c hle
    have hexp : (2 : ℝ) ^ (3 * d) = (2 : ℝ) ^ (3 * d - 2 * a - 3 * b - 3 * c) * (4 : ℝ) ^ a * (8 : ℝ) ^ b * (8 : ℝ) ^ c := by
      have h4 : (4 : ℝ) ^ a = (2 : ℝ) ^ (2 * a) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      have h8b : (8 : ℝ) ^ b = (2 : ℝ) ^ (3 * b) := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      have h8c : (8 : ℝ) ^ c = (2 : ℝ) ^ (3 * c) := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      rw [h4, h8b, h8c, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    have h8d : (8 : ℝ) ^ d = (2 : ℝ) ^ (3 * d) := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    rw [h8d, hexp, div_pow, div_pow, div_pow]
    have h4ne : (4 : ℝ) ^ a ≠ 0 := by positivity
    have h8bne : (8 : ℝ) ^ b ≠ 0 := by positivity
    have h8cne : (8 : ℝ) ^ c ≠ 0 := by positivity
    field_simp [h4ne, h8bne, h8cne]
  have h1 : ∀ (b c : ℕ) (hbc : b + c ≤ d) (r : P1) (a : ℕ), totalDeg1Le (d - b - c) a r = true →
      ev3 (eBoxPoly1 d b c a r) X Y Z =
      (8 : ℝ) ^ d * ((1 + 7 * X) / 4) ^ a * ((1 + 9 * Y) / 8) ^ b * ((1 + 5 * Z) / 8) ^ c *
        ev1 r ((1 + 7 * X) / 4) := by
    intro b c hbc r
    induction r with
    | nil => intro a _; simp [eBoxPoly1, ev3, ev1]
    | cons coeff ps ih =>
      intro a h
      simp only [totalDeg1Le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [eBoxPoly1, ev3_add, ev3_smul, ev3_mul, ev3_pow3, ev3_E1_4, ev3_E2_8, ev3_E3_8,
        ev1, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [ih (a + 1) h.2]
      rcases h.1 with hc0 | hale
      · subst hc0; simp only [Int.cast_zero, zero_mul, zero_add, pow_succ']; ring
      · have hle : a + b + c ≤ d := by omega
        have hp := hpow2 a b c hle
        rw [pow_succ']
        linear_combination (coeff : ℝ) * hp
  have h1_zero : ∀ (b c a : ℕ) (r : P1), r.all (· == 0) = true →
      ev3 (eBoxPoly1 d b c a r) X Y Z = 0 ∧ ev1 r ((1 + 7 * X) / 4) = 0 := by
    intro b c a r
    induction r generalizing a with
    | nil => intro _; simp [eBoxPoly1, ev3, ev1]
    | cons coeff ps ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hL, hR⟩ := ih (a + 1) h.2
      simp [eBoxPoly1, ev3_add, ev3_smul, h.1, hL, ev1, hR]
  have h2 : ∀ (c : ℕ) (hc : c ≤ d) (s : P2) (b : ℕ), totalDeg2Le (d - c) b s = true →
      ev3 (eBoxPoly2 d c b s) X Y Z =
      (8 : ℝ) ^ d * ((1 + 9 * Y) / 8) ^ b * ((1 + 5 * Z) / 8) ^ c *
        ev2 s ((1 + 7 * X) / 4) ((1 + 9 * Y) / 8) := by
    intro c hc s
    induction s with
    | nil => intro b _; simp [eBoxPoly2, ev3, ev2]
    | cons r ps ih =>
      intro b h
      simp only [totalDeg2Le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [eBoxPoly2, ev3_add, ev2]
      rw [ih (b + 1) h.2]
      rcases h.1 with ⟨hble, hr⟩ | hrz
      · have hr' : totalDeg1Le (d - b - c) 0 r = true := by
          have : d - c - b = d - b - c := by omega
          rwa [← this]
        rw [h1 b c (by omega) r 0 hr', pow_zero, mul_one, pow_succ']; ring
      · obtain ⟨hL, hR⟩ := h1_zero b c 0 r hrz
        rw [hL, hR, zero_add, zero_add, pow_succ']; ring
  have h2_zero : ∀ (c b : ℕ) (s : P2), s.all (fun r => r.all (· == 0)) = true →
      ev3 (eBoxPoly2 d c b s) X Y Z = 0 ∧ ev2 s ((1 + 7 * X) / 4) ((1 + 9 * Y) / 8) = 0 := by
    intro c b s
    induction s generalizing b with
    | nil => intro _; simp [eBoxPoly2, ev3, ev2]
    | cons r ps ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hL1, hR1⟩ := h1_zero b c 0 r h.1
      obtain ⟨hL2, hR2⟩ := ih (b + 1) h.2
      simp [eBoxPoly2, ev3_add, hL1, hL2, ev2, hR1, hR2]
  have h3 : ∀ (s : P3) (c : ℕ), totalDeg3Le d c s = true →
      ev3 (eBoxPoly3 d c s) X Y Z =
      (8 : ℝ) ^ d * ((1 + 5 * Z) / 8) ^ c *
        ev3 s ((1 + 7 * X) / 4) ((1 + 9 * Y) / 8) ((1 + 5 * Z) / 8) := by
    intro s
    induction s with
    | nil => intro c _; simp [eBoxPoly3, ev3]
    | cons sl ps ih =>
      intro c h
      simp only [totalDeg3Le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [eBoxPoly3, ev3_add, ev3]
      rw [ih (c + 1) h.2]
      rcases h.1 with ⟨hcle, hsl⟩ | hslz
      · rw [h2 c hcle sl 0 hsl, pow_zero, mul_one, pow_succ']; ring
      · obtain ⟨hL, hR⟩ := h2_zero c 0 sl hslz
        rw [hL, hR, zero_add, zero_add, pow_succ']; ring
  simpa using h3 p 0 hd

lemma evZ3_eBoxPoly3 (d : ℕ) (Bx By Bz : ℤ) (p : P3) :
    evZ3 Bx By Bz (eBoxPoly3 d 0 p) = eBoxZ3 d Bx By Bz 0 1 p := by
  have h1 : ∀ (b c a : ℕ) (r : P1),
      evZ3 Bx By Bz (eBoxPoly1 d b c a r) =
      eBoxZ1 d b c (1 + 7 * Bx) ((1 + 9 * By) ^ b) ((1 + 5 * Bz) ^ c) a ((1 + 7 * Bx) ^ a) r := by
    intro b c a r
    induction r generalizing a with
    | nil => simp [eBoxPoly1, eBoxZ1, evZ3]
    | cons coeff ps ih =>
      have hcast : ((evZ3 Bx By Bz (eBoxPoly1 d b c a (coeff :: ps)) : ℤ) : ℝ) =
          ((eBoxZ1 d b c (1 + 7 * Bx) ((1 + 9 * By) ^ b) ((1 + 5 * Bz) ^ c) a ((1 + 7 * Bx) ^ a) (coeff :: ps) : ℤ) : ℝ) := by
        simp only [eBoxPoly1, eBoxZ1, cast_evZ3, ev3_add, ev3_smul, ev3_mul, ev3_pow3,
          ev3_E1_4, ev3_E2_8, ev3_E3_8, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [← cast_evZ3, ih (a + 1)]
        simp only [pow_succ]; ring
      exact_mod_cast hcast
  have h2 : ∀ (c b : ℕ) (s : P2),
      evZ3 Bx By Bz (eBoxPoly2 d c b s) =
      eBoxZ2 d c (1 + 7 * Bx) (1 + 9 * By) ((1 + 5 * Bz) ^ c) b ((1 + 9 * By) ^ b) s := by
    intro c b s
    induction s generalizing b with
    | nil => simp [eBoxPoly2, eBoxZ2, evZ3]
    | cons r ps ih =>
      have hcast : ((evZ3 Bx By Bz (eBoxPoly2 d c b (r :: ps)) : ℤ) : ℝ) =
          ((eBoxZ2 d c (1 + 7 * Bx) (1 + 9 * By) ((1 + 5 * Bz) ^ c) b ((1 + 9 * By) ^ b) (r :: ps) : ℤ) : ℝ) := by
        simp only [eBoxPoly2, eBoxZ2, cast_evZ3, ev3_add, Int.cast_add]
        rw [← cast_evZ3, ← cast_evZ3, h1 b c 0 r, ih (b + 1)]
        simp [pow_succ]
      exact_mod_cast hcast
  have h3 : ∀ (c : ℕ) (s : P3),
      evZ3 Bx By Bz (eBoxPoly3 d c s) = eBoxZ3 d Bx By Bz c ((1 + 5 * Bz) ^ c) s := by
    intro c s
    induction s generalizing c with
    | nil => simp [eBoxPoly3, eBoxZ3, evZ3]
    | cons sl ps ih =>
      have hcast : ((evZ3 Bx By Bz (eBoxPoly3 d c (sl :: ps)) : ℤ) : ℝ) =
          ((eBoxZ3 d Bx By Bz c ((1 + 5 * Bz) ^ c) (sl :: ps) : ℤ) : ℝ) := by
        simp only [eBoxPoly3, eBoxZ3, cast_evZ3, ev3_add, Int.cast_add]
        rw [← cast_evZ3, ← cast_evZ3, h2 c 0 sl, ih (c + 1)]
        simp [pow_succ]
      exact_mod_cast hcast
  simpa using h3 0 p

lemma norm3At_eBoxPoly3 {M : ℤ} (hM : 0 ≤ M) (d : ℕ) (p : P3) :
    norm3At M (eBoxPoly3 d 0 p) ≤ eBoxN3 d M 0 1 p := by
  have hE1 : norm3At M E1_4 = 8 := by simp [E1_4, norm3At, norm2, norm1]
  have hE2 : norm3At M E2_8 = 10 := by simp [E2_8, norm3At, norm2, norm1]
  have hE3 : norm3At M E3_8 = 1 + 5 * M := by simp [E3_8, norm3At, norm2, norm1]; ring
  have h1 : ∀ (b c a : ℕ) (r : P1),
      norm3At M (eBoxPoly1 d b c a r) ≤ eBoxN1 d b c 8 (10 ^ b) ((1 + 5 * M) ^ c) a (8 ^ a) r := by
    intro b c a r
    induction r generalizing a with
    | nil => simp [eBoxPoly1, eBoxN1, norm3At]
    | cons coeff ps ih =>
      simp only [eBoxPoly1, eBoxN1]
      refine (norm3At_add hM _ _).trans (add_le_add ?_ (by simpa [pow_succ] using ih (a + 1)))
      rw [norm3At_smul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (3 * d - 2 * a - 3 * b - 3 * c))]
      have ha := norm3At_pow3 hM E1_4 a; rw [hE1] at ha
      have hb := norm3At_pow3 hM E2_8 b; rw [hE2] at hb
      have hc := norm3At_pow3 hM E3_8 c; rw [hE3] at hc
      have hm1 := (norm3At_mul hM (pow3 E2_8 b) (pow3 E3_8 c)).trans
        (mul_le_mul hb hc (norm3At_nonneg hM _) (by positivity))
      have hm2 := (norm3At_mul hM (pow3 E1_4 a) (mul3 (pow3 E2_8 b) (pow3 E3_8 c))).trans
        (mul_le_mul ha hm1 (norm3At_nonneg hM _) (by positivity))
      have hcoef_nn : 0 ≤ |coeff| * (2 : ℤ) ^ (3 * d - 2 * a - 3 * b - 3 * c) := by positivity
      have := mul_le_mul_of_nonneg_left hm2 hcoef_nn
      linarith
  have h2 : ∀ (c b : ℕ) (s : P2),
      norm3At M (eBoxPoly2 d c b s) ≤ eBoxN2 d c 8 10 ((1 + 5 * M) ^ c) b (10 ^ b) s := by
    intro c b s
    induction s generalizing b with
    | nil => simp [eBoxPoly2, eBoxN2, norm3At]
    | cons r ps ih =>
      simp only [eBoxPoly2, eBoxN2]
      refine (norm3At_add hM _ _).trans (add_le_add ?_ (by simpa [pow_succ] using ih (b + 1)))
      simpa using h1 b c 0 r
  have h3 : ∀ (c : ℕ) (s : P3),
      norm3At M (eBoxPoly3 d c s) ≤ eBoxN3 d M c ((1 + 5 * M) ^ c) s := by
    intro c s
    induction s generalizing c with
    | nil => simp [eBoxPoly3, eBoxN3, norm3At]
    | cons sl ps ih =>
      simp only [eBoxPoly3, eBoxN3]
      refine (norm3At_add hM _ _).trans (add_le_add ?_ (by simpa [pow_succ] using ih (c + 1)))
      simpa using h2 c 0 sl
  simpa using h3 0 p

lemma mlen3_eBoxPoly3 (d : ℕ) (p : P3) : mlen3 (eBoxPoly3 d 0 p) ≤ 2 * mlen3 p + mlenY3 p + p.length + 3 := by
  have hE1 : mlen3 E1_4 = 2 := by decide
  have hE2 : mlen3 E2_8 = 1 := by decide
  have hE3 : mlen3 E3_8 = 1 := by decide
  have h1 : ∀ (b c a : ℕ) (r : P1), mlen3 (eBoxPoly1 d b c a r) ≤ 2 * (a + r.length) + b + c + 3 := by
    intro b c a r
    induction r generalizing a with
    | nil => simp [eBoxPoly1, mlen3]
    | cons coeff ps ih =>
      simp only [eBoxPoly1, List.length_cons]
      have hadd := mlen3_add
        (smul3 (coeff * (2 : ℤ) ^ (3 * d - 2 * a - 3 * b - 3 * c))
          (mul3 (pow3 E1_4 a) (mul3 (pow3 E2_8 b) (pow3 E3_8 c))))
        (eBoxPoly1 d b c (a + 1) ps)
      rw [mlen3_smul] at hadd
      have hm1 := mlen3_mul (pow3 E1_4 a) (mul3 (pow3 E2_8 b) (pow3 E3_8 c))
      have hm2 := mlen3_mul (pow3 E2_8 b) (pow3 E3_8 c)
      have hp1 := mlen3_pow3 E1_4 a; rw [hE1] at hp1
      have hp2 := mlen3_pow3 E2_8 b; rw [hE2] at hp2
      have hp3 := mlen3_pow3 E3_8 c; rw [hE3] at hp3
      have htail := ih (a + 1)
      omega
  have h2 : ∀ (c b : ℕ) (s : P2), mlen3 (eBoxPoly2 d c b s) ≤ 2 * mlen2 s + (b + s.length) + c + 3 := by
    intro c b s
    induction s generalizing b with
    | nil => simp [eBoxPoly2, mlen3]
    | cons r ps ih =>
      simp only [eBoxPoly2, mlen2, List.length_cons]
      have hadd := mlen3_add (eBoxPoly1 d b c 0 r) (eBoxPoly2 d c (b + 1) ps)
      have hr := h1 b c 0 r
      have ht := ih (b + 1)
      omega
  have h3 : ∀ (c : ℕ) (s : P3), mlen3 (eBoxPoly3 d c s) ≤ 2 * mlen3 s + mlenY3 s + (c + s.length) + 3 := by
    intro c s
    induction s generalizing c with
    | nil => simp [eBoxPoly3, mlen3]
    | cons sl ps ih =>
      simp only [eBoxPoly3, mlen3, mlenY3, List.length_cons]
      have hadd := mlen3_add (eBoxPoly2 d c 0 sl) (eBoxPoly3 d (c + 1) ps)
      have hs := h2 c 0 sl
      have ht := ih (c + 1)
      omega
  simpa using h3 0 p

lemma length_eBoxPoly3 (d : ℕ) (p : P3) : (eBoxPoly3 d 0 p).length ≤ mlen3 p + mlenY3 p + 2 * p.length + 3 := by
  have hE1 : E1_4.length = 1 := rfl
  have hE2 : E2_8.length = 1 := rfl
  have hE3 : E3_8.length = 2 := rfl
  have h1 : ∀ (b c a : ℕ) (r : P1), (eBoxPoly1 d b c a r).length ≤ (a + r.length) + b + 2 * c + 3 := by
    intro b c a r
    induction r generalizing a with
    | nil => simp [eBoxPoly1]
    | cons coeff ps ih =>
      simp only [eBoxPoly1, length_add3, length_smul3, List.length_cons]
      have hm1 := length_mul3 (pow3 E1_4 a) (mul3 (pow3 E2_8 b) (pow3 E3_8 c))
      have hm2 := length_mul3 (pow3 E2_8 b) (pow3 E3_8 c)
      have hp1 := length_pow3 E1_4 a; rw [hE1] at hp1
      have hp2 := length_pow3 E2_8 b; rw [hE2] at hp2
      have hp3 := length_pow3 E3_8 c; rw [hE3] at hp3
      have htail := ih (a + 1)
      omega
  have h2 : ∀ (c b : ℕ) (s : P2), (eBoxPoly2 d c b s).length ≤ mlen2 s + (b + s.length) + 2 * c + 3 := by
    intro c b s
    induction s generalizing b with
    | nil => simp [eBoxPoly2]
    | cons r ps ih =>
      simp only [eBoxPoly2, length_add3, mlen2, List.length_cons]
      have hr := h1 b c 0 r
      have ht := ih (b + 1)
      omega
  have h3 : ∀ (c : ℕ) (s : P3), (eBoxPoly3 d c s).length ≤ mlen3 s + mlenY3 s + 2 * (c + s.length) + 3 := by
    intro c s
    induction s generalizing c with
    | nil => simp [eBoxPoly3]
    | cons sl ps ih =>
      simp only [eBoxPoly3, length_add3, mlen3, mlenY3, List.length_cons]
      have hs := h2 c 0 sl
      have ht := ih (c + 1)
      omega
  simpa using h3 0 p

/-- Symmetric slice grid `[-M, ..., M]` of length `2 * M + 1`. -/
def sliceGrid (M : ℕ) : List ℤ :=
  (List.range (2 * M + 1)).map (fun (i : ℕ) => Int.ofNat i - Int.ofNat M)

lemma sliceGrid_length (M : ℕ) : (sliceGrid M).length = 2 * M + 1 := by simp [sliceGrid]
lemma sliceGrid_nodup (M : ℕ) : (sliceGrid M).Nodup :=
  List.nodup_range.map (fun _ _ h => by simp only [Int.ofNat_eq_natCast] at h; omega)
lemma sliceGrid_abs_le (M : ℕ) : ∀ z ∈ sliceGrid M, |z| ≤ (M : ℤ) := by
  intro z hz
  simp only [sliceGrid, List.mem_map, List.mem_range] at hz
  rcases hz with ⟨i, hi, rfl⟩
  simp only [Int.ofNat_eq_natCast]
  rw [abs_le]; omega

/-- Check 2: `8^d * ev3 Phi3_e ((1+7X)/4) ((1+9Y)/8) ((1+5Z)/8) = ev3 Phi3_xyz X Y Z`. -/
def eBoxSN1 (d b c : ℕ) (e1v : ℕ) (e2p e3p : SN) : ℕ → ℕ → P1 → SN
  | _, _, [] => (false, 0)
  | a, e1p, coeff :: ps =>
    let sc := Nat.mul (Nat.pow 2 (3 * d - 2 * a - 3 * b - 3 * c)) e1p
    let term := snMul (snMul (snMulNat sc (snOfInt coeff)) e2p) e3p
    snAdd term (eBoxSN1 d b c e1v e2p e3p (a + 1) (Nat.mul e1p e1v) ps)

def eBoxSN2 (d c : ℕ) (e1v e2v : ℕ) (e3p : SN) : ℕ → ℕ → P2 → SN
  | _, _, [] => (false, 0)
  | b, e2p, r :: ps =>
    snAdd (eBoxSN1 d b c e1v (false, e2p) e3p 0 1 r)
          (eBoxSN2 d c e1v e2v e3p (b + 1) (Nat.mul e2p e2v) ps)

def eBoxSN3 (d : ℕ) (e1v e2v : ℕ) (e3v : SN) : ℕ → SN → P3 → SN
  | _, _, [] => (false, 0)
  | c, e3p, s :: ps =>
    snAdd (eBoxSN2 d c e1v e2v e3p 0 1 s)
          (eBoxSN3 d e1v e2v e3v (c + 1) (snMul e3p e3v) ps)

lemma snToZ_eBoxSN1 (d b c : ℕ) (e1v : ℕ) (e2p e3p : SN) : ∀ (a : ℕ) (e1p : ℕ) (r : P1),
    snToZ (eBoxSN1 d b c e1v e2p e3p a e1p r) =
    eBoxZ1 d b c (e1v : ℤ) (snToZ e2p) (snToZ e3p) a (e1p : ℤ) r
  | _, _, [] => rfl
  | a, e1p, coeff :: ps => by
    simp only [eBoxSN1, eBoxZ1, snToZ_snAdd, snToZ_snMul, snToZ_snMulNat, snToZ_snOfInt]
    rw [snToZ_eBoxSN1 d b c e1v e2p e3p (a + 1) (Nat.mul e1p e1v) ps]
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

lemma snToZ_eBoxSN2 (d c : ℕ) (e1v e2v : ℕ) (e3p : SN) : ∀ (b : ℕ) (e2p : ℕ) (s : P2),
    snToZ (eBoxSN2 d c e1v e2v e3p b e2p s) =
    eBoxZ2 d c (e1v : ℤ) (e2v : ℤ) (snToZ e3p) b (e2p : ℤ) s
  | _, _, [] => rfl
  | b, e2p, r :: ps => by
    simp only [eBoxSN2, eBoxZ2, snToZ_snAdd, snToZ_eBoxSN1]
    rw [snToZ_eBoxSN2 d c e1v e2v e3p (b + 1) (Nat.mul e2p e2v) ps]
    simp only [snToZ, Bool.false_eq_true, ↓reduceIte, Nat.mul_eq, Nat.cast_mul, Nat.cast_one]

lemma snToZ_eBoxSN3 (d : ℕ) (B Bn : ℕ) (z : ℤ) : ∀ (c : ℕ) (e3p : SN) (p : P3),
    snToZ (eBoxSN3 d (Nat.add 1 (Nat.mul 7 B)) (Nat.add 1 (Nat.mul 9 Bn))
      (snAdd (false, 1) (snMulNat 5 (snOfInt z))) c e3p p) =
    eBoxZ3 d (B : ℤ) (Bn : ℤ) z c (snToZ e3p) p
  | _, _, [] => rfl
  | c, e3p, s :: ps => by
    simp only [eBoxSN3, eBoxZ3, snToZ_snAdd, snToZ_eBoxSN2]
    rw [snToZ_eBoxSN3 d B Bn z (c + 1) _ ps]
    simp only [snToZ_snMul, snToZ_snAdd, snToZ_snMulNat, snToZ_snOfInt, snToZ_one,
      Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]

def checkPhi3Box (d kB n : ℕ) (Phi3_e Phi3_xyz : P3) : Bool :=
  let M : ℕ := (mlen3 Phi3_e + mlenY3 Phi3_e + 2 * Phi3_e.length + 3 + Phi3_xyz.length) / 2 + 1
  let B_nat : ℕ := Nat.pow 2 kB
  let Bn_nat : ℕ := Nat.pow B_nat n
  let e1v : ℕ := Nat.add 1 (Nat.mul 7 B_nat)
  let e2v : ℕ := Nat.add 1 (Nat.mul 9 Bn_nat)
  let B : ℤ := ((2 ^ kB : ℕ) : ℤ)
  let zs := sliceGrid M
  totalDeg3Le d 0 Phi3_e &&
  decide (eBoxN3 d M 0 1 Phi3_e + norm3At M Phi3_xyz < B) &&
  decide (2 * mlen3 Phi3_e + mlenY3 Phi3_e + Phi3_e.length + 3 ≤ n) &&
  decide (mlen3 Phi3_xyz ≤ n) &&
  zs.all fun z =>
    let zN := snOfInt z
    snEq (eBoxSN3 d e1v e2v (snAdd (false, 1) (snMulNat 5 zN)) 0 (false, 1) Phi3_e)
         (evN3 B_nat Bn_nat zN Phi3_xyz)

def checkPhi3BoxMeta (d kB n : ℕ) (Phi3_e Phi3_xyz : P3) : Bool :=
  let M : ℕ := (mlen3 Phi3_e + mlenY3 Phi3_e + 2 * Phi3_e.length + 3 + Phi3_xyz.length) / 2 + 1
  let B : ℤ := ((2 ^ kB : ℕ) : ℤ)
  totalDeg3Le d 0 Phi3_e &&
  decide (eBoxN3 d M 0 1 Phi3_e + norm3At M Phi3_xyz < B) &&
  decide (2 * mlen3 Phi3_e + mlenY3 Phi3_e + Phi3_e.length + 3 ≤ n) &&
  decide (mlen3 Phi3_xyz ≤ n)

def checkPhi3BoxSlice (d kB n : ℕ) (Phi3_e Phi3_xyz : P3) (z : ℤ) : Bool :=
  let B_nat : ℕ := Nat.pow 2 kB
  let Bn_nat : ℕ := Nat.pow B_nat n
  let e1v : ℕ := Nat.add 1 (Nat.mul 7 B_nat)
  let e2v : ℕ := Nat.add 1 (Nat.mul 9 Bn_nat)
  let zN := snOfInt z
  snEq (eBoxSN3 d e1v e2v (snAdd (false, 1) (snMulNat 5 zN)) 0 (false, 1) Phi3_e)
       (evN3 B_nat Bn_nat zN Phi3_xyz)

lemma checkPhi3Box_of_parts {d kB n : ℕ} {Phi3_e Phi3_xyz : P3}
    (hmeta : checkPhi3BoxMeta d kB n Phi3_e Phi3_xyz = true)
    (hslices : ∀ z ∈ sliceGrid ((mlen3 Phi3_e + mlenY3 Phi3_e + 2 * Phi3_e.length + 3 + Phi3_xyz.length) / 2 + 1),
      checkPhi3BoxSlice d kB n Phi3_e Phi3_xyz z = true) :
    checkPhi3Box d kB n Phi3_e Phi3_xyz = true := by
  unfold checkPhi3Box
  unfold checkPhi3BoxMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta ⊢
  refine ⟨hmeta, List.all_eq_true.mpr fun z hz => hslices z hz⟩

lemma checkPhi3Box_sound {d kB n : ℕ} {Phi3_e Phi3_xyz : P3}
    (h : checkPhi3Box d kB n Phi3_e Phi3_xyz = true) (X Y Z : ℝ) :
    (8 : ℝ) ^ d * ev3 Phi3_e ((1 + 7 * X) / 4) ((1 + 9 * Y) / 8) ((1 + 5 * Z) / 8) =
    ev3 Phi3_xyz X Y Z := by
  simp only [checkPhi3Box, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hdeg, hnorm⟩, hml1⟩, hml2⟩, hslices⟩ := h
  set M : ℕ := (mlen3 Phi3_e + mlenY3 Phi3_e + 2 * Phi3_e.length + 3 + Phi3_xyz.length) / 2 + 1
  set B : ℤ := ((2 ^ kB : ℕ) : ℤ)
  set diff : P3 := add3 (eBoxPoly3 d 0 Phi3_e) (smul3 (-1) Phi3_xyz)
  have hzero : ev3 diff X Y Z = 0 := by
    refine ev3_eq_zero_of_slices (B := B) (M := (M : ℤ)) (n := n) (zs := sliceGrid M) diff
      (sliceGrid_nodup M) ?_ (sliceGrid_abs_le M) ?_ ?_ ?_ X Y Z
    · rw [sliceGrid_length]
      have h1 := length_eBoxPoly3 d Phi3_e
      have h2 : diff.length = max (eBoxPoly3 d 0 Phi3_e).length Phi3_xyz.length := by
        simp [diff, length_add3, length_smul3]
      omega
    · have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
      refine lt_of_le_of_lt ((norm3At_add hM0 _ _).trans ?_) hnorm
      rw [norm3At_smul, abs_neg, abs_one, one_mul]
      exact add_le_add (norm3At_eBoxPoly3 hM0 d Phi3_e) le_rfl
    · have h1 := mlen3_eBoxPoly3 d Phi3_e
      have h2 := mlen3_add (eBoxPoly3 d 0 Phi3_e) (smul3 (-1) Phi3_xyz)
      rw [mlen3_smul] at h2; dsimp only [diff]; omega
    · intro z hz
      have hzeq0 := snEq_eq_true (List.all_eq_true.mp hslices z hz)
      rw [snToZ_eBoxSN3, snToZ_evN3] at hzeq0
      have hzeq : eBoxZ3 d B (B ^ n) z 0 1 Phi3_e = evZ3 B (B ^ n) z Phi3_xyz := by
        simpa [B, snToZ_one, Nat.pow_eq, Int.natCast_pow] using hzeq0
      have hcast : ((evZ3 B (B ^ n) z diff : ℤ) : ℝ) = 0 := by
        simp only [diff, cast_evZ3, ev3_add, ev3_smul, Int.cast_neg, Int.cast_one]
        rw [← cast_evZ3, ← cast_evZ3, evZ3_eBoxPoly3, hzeq]; ring
      exact_mod_cast hcast
  simp only [diff, ev3_add, ev3_smul, Int.cast_neg, Int.cast_one] at hzero
  rw [← ev3_eBoxPoly3 Phi3_e hdeg X Y Z]
  linarith

/-- Check 3: `cPhi * Phi3_xyz + cSOS * sosPolyC cN cD sos_tri = R_tri` via multi-slice + 2D Kronecker! -/
def checkTriSOS (cN cD cPhi cSOS : ℤ) (kB n : ℕ) (Phi3_xyz : P3) (sos_tri : List (List SosTerm3)) (R_tri : P3) : Bool :=
  let maxLen : ℕ := max (max Phi3_xyz.length (sosLenC cN cD sos_tri)) R_tri.length
  let M : ℕ := maxLen / 2 + 1
  let B : ℤ := ((2 ^ kB : ℕ) : ℤ)
  let Bn : ℤ := B ^ n
  let zs := sliceGrid M
  decide (0 < cPhi) && decide (0 < cSOS) &&
  decide (|cPhi| * norm3At M Phi3_xyz + |cSOS| * sosNC cN cD M sos_tri + norm3At M R_tri < B) &&
  decide (mlen3 Phi3_xyz ≤ n) && decide (sosLC cN cD sos_tri ≤ n) && decide (mlen3 R_tri ≤ n) &&
  zs.all fun z => decide (cPhi * evZ3 B Bn z Phi3_xyz + cSOS * sosZC cN cD B Bn z sos_tri = evZ3 B Bn z R_tri)

/-- Metadata check for Check 3 (norm/degree bounds only, without evaluating slices). -/
def checkTriSOSMeta (cN cD cPhi cSOS : ℤ) (kB n : ℕ) (Phi3_xyz : P3) (sos_tri : List (List SosTerm3)) (R_tri : P3) : Bool :=
  let maxLen : ℕ := max (max Phi3_xyz.length (sosLenC cN cD sos_tri)) R_tri.length
  let M : ℕ := maxLen / 2 + 1
  let B : ℤ := ((2 ^ kB : ℕ) : ℤ)
  decide (0 < cPhi) && decide (0 < cSOS) &&
  decide (|cPhi| * norm3At M Phi3_xyz + |cSOS| * sosNC cN cD M sos_tri + norm3At M R_tri < B) &&
  decide (mlen3 Phi3_xyz ≤ n) && decide (sosLC cN cD sos_tri ≤ n) && decide (mlen3 R_tri ≤ n)

/-- Single-slice check for Check 3 at integer slice `z` using pure-`Nat` sign-magnitude `SN` arithmetic. -/
def checkTriSOSSlice (cN cD cPhi cSOS : ℤ) (kB n : ℕ) (Phi3_xyz : P3) (sos_tri : List (List SosTerm3)) (R_tri : P3) (z : ℤ) : Bool :=
  let B : ℕ := Nat.pow 2 kB
  let Bn : ℕ := Nat.pow B n
  let zN : SN := snOfInt z
  let lhs := snAdd (snMul (snOfInt cPhi) (evN3 B Bn zN Phi3_xyz))
                   (snMul (snOfInt cSOS) (sosZNC cN cD B Bn zN sos_tri))
  let rhs := evN3 B Bn zN R_tri
  snEq lhs rhs

lemma checkTriSOSSlice_eq_Z {cN cD cPhi cSOS : ℤ} {kB n : ℕ}
    {Phi3_xyz : P3} {sos_tri : List (List SosTerm3)} {R_tri : P3} {z : ℤ}
    (h : checkTriSOSSlice cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri z = true) :
    cPhi * evZ3 ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z Phi3_xyz +
    cSOS * sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z sos_tri =
    evZ3 ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z R_tri := by
  unfold checkTriSOSSlice at h
  have heq := snEq_eq_true h
  simp only [snToZ_snAdd, snToZ_snMul, snToZ_snOfInt, snToZ_evN3, snToZ_sosZNC] at heq
  simpa [Nat.pow_eq, Int.natCast_pow] using heq

lemma checkTriSOS_of_parts {cN cD cPhi cSOS : ℤ} {kB n : ℕ}
    {Phi3_xyz : P3} {sos_tri : List (List SosTerm3)} {R_tri : P3}
    (hmeta : checkTriSOSMeta cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri = true)
    (hslices : (sliceGrid (max (max Phi3_xyz.length (sosLenC cN cD sos_tri)) R_tri.length / 2 + 1)).all
      (checkTriSOSSlice cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri) = true) :
    checkTriSOS cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri = true := by
  unfold checkTriSOS
  unfold checkTriSOSMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta ⊢
  refine ⟨hmeta, List.all_eq_true.mpr fun z hz => ?_⟩
  exact decide_eq_true (checkTriSOSSlice_eq_Z (List.all_eq_true.mp hslices z hz))

lemma checkTriSOS_of_parts_Z {cN cD cPhi cSOS : ℤ} {kB n : ℕ}
    {Phi3_xyz : P3} {sos_tri : List (List SosTerm3)} {R_tri : P3}
    (hmeta : checkTriSOSMeta cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri = true)
    (hslices : ∀ z ∈ sliceGrid (max (max Phi3_xyz.length (sosLenC cN cD sos_tri)) R_tri.length / 2 + 1),
      cPhi * evZ3 ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z Phi3_xyz +
      cSOS * sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z sos_tri =
      evZ3 ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z R_tri) :
    checkTriSOS cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri = true := by
  unfold checkTriSOS
  unfold checkTriSOSMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta ⊢
  exact ⟨hmeta, List.all_eq_true.mpr fun z hz => decide_eq_true (hslices z hz)⟩

def checkTriSOSSplitPart (cN cD : ℤ) (kB n : ℕ) (chunks : List (List SosTerm3)) (z : ℤ) (v : SN) : Bool :=
  let B : ℕ := Nat.pow 2 kB
  let Bn : ℕ := Nat.pow B n
  snEq (sosZNC cN cD B Bn (snOfInt z) chunks) v

def checkTriSOSSplitFinal (cN cD cPhi cSOS : ℤ) (kB n : ℕ) (Phi3_xyz : P3)
    (chunksRest : List (List SosTerm3)) (R_tri : P3) (z : ℤ) (v0 v1 : SN) : Bool :=
  let B : ℕ := Nat.pow 2 kB
  let Bn : ℕ := Nat.pow B n
  let zN : SN := snOfInt z
  let sTot := snAdd (snAdd v0 v1) (sosZNC cN cD B Bn zN chunksRest)
  let lhs := snAdd (snMul (snOfInt cPhi) (evN3 B Bn zN Phi3_xyz)) (snMul (snOfInt cSOS) sTot)
  snEq lhs (evN3 B Bn zN R_tri)

lemma sosZC_aux_append (W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz : ℤ)
    (a b : List (List SosTerm3)) :
    sosZC_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz (a ++ b) =
    sosZC_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz a +
    sosZC_aux W0 W1 W2 W3 W4 D2 G11 G12 G22 Bx By Bz b := by
  induction a with
  | nil => simp [sosZC_aux]
  | cons hd tl ih => simp only [List.cons_append, sosZC_aux, ih]; ring

lemma triSOSSlice_of_split3 {cN cD cPhi cSOS : ℤ} {kB n k1 k2 : ℕ}
    {Phi3_xyz : P3} {sos_tri : List (List SosTerm3)} {R_tri : P3} {z : ℤ} {v0 v1 : SN}
    (h0 : checkTriSOSSplitPart cN cD kB n (sos_tri.take k1) z v0 = true)
    (h1 : checkTriSOSSplitPart cN cD kB n ((sos_tri.drop k1).take k2) z v1 = true)
    (h2 : checkTriSOSSplitFinal cN cD cPhi cSOS kB n Phi3_xyz (sos_tri.drop (k1 + k2)) R_tri z v0 v1 = true) :
    cPhi * evZ3 ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z Phi3_xyz +
    cSOS * sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z sos_tri =
    evZ3 ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z R_tri := by
  have heq0 := snEq_eq_true h0
  have heq1 := snEq_eq_true h1
  have heq2 := snEq_eq_true h2
  simp only [snToZ_sosZNC, snToZ_snAdd, snToZ_snMul, snToZ_snOfInt, snToZ_evN3] at heq0 heq1 heq2
  have hsplit : sos_tri = sos_tri.take k1 ++ (sos_tri.drop k1).take k2 ++ sos_tri.drop (k1 + k2) := by
    rw [List.append_assoc, show sos_tri.drop (k1 + k2) = (sos_tri.drop k1).drop k2 by
          rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop, List.take_append_drop]
  have hsos : sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z sos_tri =
      snToZ v0 + snToZ v1 + sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z (sos_tri.drop (k1 + k2)) := by
    conv_lhs => rw [hsplit]
    unfold sosZC
    rw [sosZC_aux_append, sosZC_aux_append]
    have h0' : sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z (sos_tri.take k1) = snToZ v0 := by
      simpa [Nat.pow_eq, Int.natCast_pow] using heq0
    have h1' : sosZC cN cD ((2 ^ kB : ℕ) : ℤ) (((2 ^ kB : ℕ) : ℤ) ^ n) z ((sos_tri.drop k1).take k2) = snToZ v1 := by
      simpa [Nat.pow_eq, Int.natCast_pow] using heq1
    unfold sosZC at h0' h1'
    rw [h0', h1']
  rw [hsos]
  simpa [Nat.pow_eq, Int.natCast_pow] using heq2

lemma checkTriSOS_sound {cN cD cPhi cSOS : ℤ} {kB n : ℕ}
    {Phi3_xyz : P3} {sos_tri : List (List SosTerm3)} {R_tri : P3}
    (h : checkTriSOS cN cD cPhi cSOS kB n Phi3_xyz sos_tri R_tri = true) (X Y Z : ℝ) :
    (cPhi : ℝ) * ev3 Phi3_xyz X Y Z + (cSOS : ℝ) * ev3 (sosPolyC cN cD sos_tri) X Y Z =
    ev3 R_tri X Y Z := by
  simp only [checkTriSOS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hcPhi, hcSOS⟩, hnorm⟩, hml1⟩, hml2⟩, hml3⟩, hslices⟩ := h
  set maxLen : ℕ := max (max Phi3_xyz.length (sosLenC cN cD sos_tri)) R_tri.length
  set M : ℕ := maxLen / 2 + 1
  set B : ℤ := ((2 ^ kB : ℕ) : ℤ)
  set diff : P3 := add3 (add3 (smul3 cPhi Phi3_xyz) (smul3 cSOS (sosPolyC cN cD sos_tri))) (smul3 (-1) R_tri)
  have hzero : ev3 diff X Y Z = 0 := by
    refine ev3_eq_zero_of_slices (B := B) (M := (M : ℤ)) (n := n) (zs := sliceGrid M) diff
      (sliceGrid_nodup M) ?_ (sliceGrid_abs_le M) ?_ ?_ ?_ X Y Z
    · rw [sliceGrid_length]
      have h1 := length_sosPolyC cN cD sos_tri
      have h2 : diff.length = max (max Phi3_xyz.length (sosPolyC cN cD sos_tri).length) R_tri.length := by
        simp [diff, length_add3, length_smul3]
      omega
    · have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
      refine lt_of_le_of_lt ((norm3At_add hM0 _ _).trans ?_) hnorm
      have ha := norm3At_add hM0 (smul3 cPhi Phi3_xyz) (smul3 cSOS (sosPolyC cN cD sos_tri))
      rw [norm3At_smul, norm3At_smul] at ha
      rw [norm3At_smul, abs_neg, abs_one, one_mul]
      have hs := norm3At_sosPolyC hM0 cN cD sos_tri
      have hmul : |cSOS| * norm3At M (sosPolyC cN cD sos_tri) ≤ |cSOS| * sosNC cN cD M sos_tri :=
        mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      linarith
    · have h1 := mlen3_sosPolyC cN cD sos_tri
      have h2 := mlen3_add (add3 (smul3 cPhi Phi3_xyz) (smul3 cSOS (sosPolyC cN cD sos_tri))) (smul3 (-1) R_tri)
      have h3 := mlen3_add (smul3 cPhi Phi3_xyz) (smul3 cSOS (sosPolyC cN cD sos_tri))
      rw [mlen3_smul] at h2; rw [mlen3_smul, mlen3_smul] at h3; dsimp only [diff]; omega
    · intro z hz
      have hzeq := decide_eq_true_eq.mp (List.all_eq_true.mp hslices z hz)
      have hcast : ((evZ3 B (B ^ n) z diff : ℤ) : ℝ) = 0 := by
        simp only [diff, cast_evZ3, ev3_add, ev3_smul, Int.cast_neg, Int.cast_one]
        rw [← cast_evZ3, ← cast_evZ3, ← cast_evZ3, evZ3_sosPolyC]
        have hzR := congrArg (Int.cast : ℤ → ℝ) hzeq
        push_cast at hzR; linarith
      exact_mod_cast hcast
  simp only [diff, ev3_add, ev3_smul, Int.cast_neg, Int.cast_one] at hzero
  linarith

/-! ## Section 6: Check 4 (`UniSOS`) & Master Soundness Theorem `bv_int_cert_sound` -/

/-- Evaluates `s^deg * ev1 p (num / s)` as an exact integer! -/
def ev1HomZ (num s : ℤ) : ℕ → P1 → ℤ
  | _, [] => 0
  | 0, a :: _ => a
  | deg + 1, a :: ps => a * s ^ (deg + 1) + num * ev1HomZ num s deg ps

lemma cast_ev1HomZ (num s : ℤ) (hs : (s : ℝ) ≠ 0) (deg : ℕ) (p : P1) (hp : p.length ≤ deg + 1) :
    ((ev1HomZ num s deg p : ℤ) : ℝ) = (s : ℝ) ^ deg * ev1 p ((num : ℝ) / (s : ℝ)) := by
  induction p generalizing deg with
  | nil => simp [ev1HomZ, ev1]
  | cons a ps ih =>
    cases deg with
    | zero =>
      cases ps with
      | nil => simp [ev1HomZ, ev1]
      | cons _ _ => simp at hp
    | succ deg =>
      simp only [ev1HomZ, ev1, Int.cast_add, Int.cast_mul, Int.cast_pow]
      rw [ih deg (by simpa using hp)]
      field_simp [hs]; ring

/-- Real polynomial in `w` representing `s^deg * ev1 p ((2*cD*w - (cN - cD)) / s)`! -/
noncomputable def ev1HomPolyW (cN cD : ℤ) : ℕ → P1 → Polynomial ℝ
  | _, [] => 0
  | 0, a :: _ => C (a : ℝ)
  | deg + 1, a :: ps =>
    C ((a : ℝ) * ((cN + cD : ℤ) : ℝ) ^ (deg + 1)) +
    (C (2 * (cD : ℝ)) * X - C ((cN - cD : ℤ) : ℝ)) * ev1HomPolyW cN cD deg ps

lemma eval_ev1HomPolyW (cN cD : ℤ) (hs : ((cN + cD : ℤ) : ℝ) ≠ 0) (deg : ℕ) (p : P1)
    (hp : p.length ≤ deg + 1) (w : ℝ) :
    (ev1HomPolyW cN cD deg p).eval w =
    ((cN + cD : ℤ) : ℝ) ^ deg * ev1 p ((2 * (cD : ℝ) * w - ((cN - cD : ℤ) : ℝ)) / ((cN + cD : ℤ) : ℝ)) := by
  induction p generalizing deg with
  | nil => simp [ev1HomPolyW, ev1]
  | cons a ps ih =>
    cases deg with
    | zero =>
      cases ps with
      | nil => simp [ev1HomPolyW, ev1]
      | cons _ _ => simp at hp
    | succ deg =>
      simp only [ev1HomPolyW, ev1, eval_add, eval_C, eval_mul, eval_sub, eval_X]
      rw [ih deg (by simpa using hp)]
      field_simp [hs]; ring

lemma natDegree_ev1HomPolyW (cN cD : ℤ) (deg : ℕ) (p : P1) :
    (ev1HomPolyW cN cD deg p).natDegree ≤ deg := by
  induction p generalizing deg with
  | nil => simp [ev1HomPolyW]
  | cons a ps ih =>
    cases deg with
    | zero => simp [ev1HomPolyW]
    | succ deg =>
      simp only [ev1HomPolyW]
      refine (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_C, zero_le]) ?_)
      have hlin : (C (2 * (cD : ℝ)) * X - C ((cN - cD : ℤ) : ℝ)).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp only [natDegree_C, natDegree_X, zero_add, le_refl]))
          (by simp only [natDegree_C, zero_le]))
      have hm := natDegree_mul_le (p := C (2 * (cD : ℝ)) * X - C ((cN - cD : ℤ) : ℝ))
        (q := ev1HomPolyW cN cD deg ps)
      have := ih deg
      omega

/-- Real polynomial in `w` for `DF^3 * ∑ F_k twoEqual_k(w)`, degree `≤ 2 * d`. -/
noncomputable def twoEqualPolyW (F_int : List (ℕ × ℤ × List ℤ)) : Polynomial ℝ :=
  (F_int.map fun f =>
    let fwP : Polynomial ℝ := ∑ i : Fin f.2.2.length, C (f.2.2.get i : ℝ) * chebPolyR i.1
    if f.1 = 0 then
      let f1 : ℝ := (f.2.2.sum : ℝ)
      C (f.2.1 : ℝ) * (fwP * fwP + C (2 * f1) * fwP)
    else
      C (f.2.1 : ℝ) * ((1 - X ^ 2) ^ f.1 * (fwP * fwP))).sum

lemma eval_twoEqualPolyW (F_int : List (ℕ × ℤ × List ℤ)) (w : ℝ) :
    (twoEqualPolyW F_int).eval w =
    (F_int.map fun f =>
      let fw := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 w
      if f.1 = 0 then
        (f.2.1 : ℝ) * (fw * fw + 2 * (f.2.2.sum : ℝ) * fw)
      else
        (f.2.1 : ℝ) * ((1 - w ^ 2) ^ f.1 * (fw * fw))).sum := by
  induction F_int with
  | nil => simp [twoEqualPolyW]
  | cons f fs ih =>
    have hfw : (∑ i : Fin f.2.2.length, C (f.2.2.get i : ℝ) * chebPolyR i.1).eval w =
        ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 w := by
      rw [← coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_chebPolyR]
    simp only [twoEqualPolyW, List.map_cons, List.sum_cons, eval_add] at ih ⊢
    rw [ih]; congr 1
    split_ifs
    · simp only [eval_mul, eval_add, eval_C, hfw]
    · simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, hfw]

lemma natDegree_twoEqualPolyW {d : ℕ} (F_int : List (ℕ × ℤ × List ℤ))
    (hdeg : ∀ f ∈ F_int, f.1 ≤ d ∧ f.1 + f.2.2.length ≤ d + 1) :
    (twoEqualPolyW F_int).natDegree ≤ 2 * d := by
  induction F_int with
  | nil => simp [twoEqualPolyW]
  | cons f fs ih =>
    simp only [twoEqualPolyW, List.map_cons, List.sum_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ (ih fun g hg => hdeg g (by simp [hg])))
    obtain ⟨hfk, hf⟩ := hdeg f (by simp)
    set fwP : Polynomial ℝ := ∑ i : Fin f.2.2.length, C (f.2.2.get i : ℝ) * chebPolyR i.1
    have hfw : fwP.natDegree ≤ d - f.1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      have h1 := natDegree_mul_le (p := C (f.2.2.get i : ℝ)) (q := chebPolyR i.1)
      have h2 := natDegree_chebPolyR i.1
      simp only [natDegree_C, zero_add] at h1
      have hi := i.2; omega
    split_ifs with hk0
    · refine (natDegree_mul_le).trans ?_
      simp only [natDegree_C, zero_add]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have := natDegree_mul_le (p := fwP) (q := fwP); omega
      · have := natDegree_mul_le (p := C (2 * (f.2.2.sum : ℝ))) (q := fwP)
        simp only [natDegree_C, zero_add] at this; omega
    · refine (natDegree_mul_le).trans ?_
      simp only [natDegree_C, zero_add]
      have h1 : ((1 - X ^ 2 : Polynomial ℝ) ^ f.1).natDegree ≤ 2 * f.1 := by
        have hd : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
          (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        exact (natDegree_pow_le).trans (by nlinarith)
      have h2 := natDegree_mul_le (p := (1 - X ^ 2) ^ f.1) (q := fwP * fwP)
      have h3 := natDegree_mul_le (p := fwP) (q := fwP)
      omega

/-- Check 4: univariate SOS identity on `2 * d + 1` distinct integers `w ∈ [-d, ..., d]`.
    With `c2d := (2 * cD)^(2 * d)`, dividing by `cD * DF^3 * c2d * S_uni^2 * s^(2 * d)` gives
    `(1 + twoEqual/DF^3) + ∑ (p/S_uni)^2 + (w+1)(c-w) ∑ (q/S_uni)^2 = R_uni(ξ) / (DF^3 * c2d * S_uni^2)`. -/
def checkUniSOS (d : ℕ) (cN cD DF S_uni : ℤ)
    (F_int : List (ℕ × ℤ × List ℤ)) (Y1_uni Y2_uni : List P1) (R_uni : P1) : Bool :=
  let s : ℤ := cN + cD
  let m : ℤ := cN - cD
  let c2d : ℤ := (2 * cD) ^ (2 * d)
  decide (0 < cD) && decide (0 < s) && decide (0 < DF) && decide (0 < S_uni) &&
  decide (1 ≤ d) &&
  F_int.all (fun f => decide (0 ≤ f.2.1) && decide (f.1 ≤ d) && decide (f.1 + f.2.2.length ≤ d + 1)) &&
  Y1_uni.all (fun p => decide (p.length ≤ d + 1)) &&
  Y2_uni.all (fun q => decide (q.length ≤ d)) &&
  decide (R_uni.length ≤ 2 * d + 1) &&
  (sliceGrid d).all fun w =>
    let num := 2 * cD * w - m
    let lhsF := c2d * cD * S_uni ^ 2 * s ^ (2 * d) * (DF ^ 3 + twoEqualPolyZ F_int w)
    let sumY1 := (Y1_uni.map fun p => let v := ev1HomZ num s d p; v * v).sum
    let sumY2 := (Y2_uni.map fun q => let v := ev1HomZ num s (d - 1) q; v * v).sum
    let lhsY := c2d * DF ^ 3 * cD * sumY1 + c2d * DF ^ 3 * s ^ 2 * (w + 1) * (cN - cD * w) * sumY2
    let rhs := cD * ev1HomZ num s (2 * d) R_uni
    decide (lhsF + lhsY = rhs)

lemma checkUniSOS_sound {d : ℕ} {cN cD DF S_uni : ℤ}
    {F_int : List (ℕ × ℤ × List ℤ)} {Y1_uni Y2_uni : List P1} {R_uni : P1}
    (h : checkUniSOS d cN cD DF S_uni F_int Y1_uni Y2_uni R_uni = true)
    (hDF : 0 < DF)
    {w : ℝ} (hw1 : -1 ≤ w) (hw2 : w ≤ (cN : ℝ) / (cD : ℝ)) :
    1 + ((F_int.attach.map fun ⟨f, _⟩ =>
        ((f.2.1 : ℝ) / (DF : ℝ)) * twoEqualKernel f.1 f.2.2.length
          (fun i => (f.2.2.get i : ℝ) / (DF : ℝ)) w).sum) ≤
    (norm1 R_uni : ℝ) / ((DF : ℝ) ^ 3 * ((2 * cD : ℤ) : ℝ) ^ (2 * d) * (S_uni : ℝ) ^ 2) := by
  simp only [checkUniSOS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcD, hs_pos⟩, _⟩, hS_pos⟩, hd1⟩, hFdeg_b⟩, hY1_len⟩, hY2_len⟩, hR_len⟩, hpts⟩ := h
  set s : ℤ := cN + cD
  set m : ℤ := cN - cD
  set c2d : ℤ := (2 * cD) ^ (2 * d)
  have hcD_pos : (0 : ℝ) < (cD : ℝ) := by exact_mod_cast hcD
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hc2d_pos : (0 : ℝ) < (c2d : ℝ) := by dsimp [c2d]; push_cast; positivity
  have hDF_pos : (0 : ℝ) < (DF : ℝ) := by exact_mod_cast hDF
  have hS_posR : (0 : ℝ) < (S_uni : ℝ) := by exact_mod_cast hS_pos
  have hFdeg : ∀ f ∈ F_int, f.1 ≤ d ∧ f.1 + f.2.2.length ≤ d + 1 := by
    intro f hf
    have := List.all_eq_true.mp hFdeg_b f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2⟩
  -- Build polynomial `P : Polynomial ℝ` of degree `≤ 2*d` vanishing on `sliceGrid d` (size `2*d + 1`)!
  let P_F : Polynomial ℝ := C ((c2d : ℝ) * (cD : ℝ) * (S_uni : ℝ) ^ 2 * (s : ℝ) ^ (2 * d)) *
    (C ((DF : ℝ) ^ 3) + twoEqualPolyW F_int)
  let P_Y1 : Polynomial ℝ := C ((c2d : ℝ) * (DF : ℝ) ^ 3 * (cD : ℝ)) *
    (Y1_uni.map fun p => (ev1HomPolyW cN cD d p) * (ev1HomPolyW cN cD d p)).sum
  let P_Y2 : Polynomial ℝ := C ((c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2) * (X + 1) * (C (cN : ℝ) - C (cD : ℝ) * X) *
    (Y2_uni.map fun q => (ev1HomPolyW cN cD (d - 1) q) * (ev1HomPolyW cN cD (d - 1) q)).sum
  let P_R : Polynomial ℝ := C (cD : ℝ) * ev1HomPolyW cN cD (2 * d) R_uni
  let P : Polynomial ℝ := P_F + P_Y1 + P_Y2 - P_R
  have hP_deg : P.natDegree ≤ 2 * d := by
    have hdF : P_F.natDegree ≤ 2 * d := by
      refine (natDegree_mul_le).trans ?_
      simp only [natDegree_C, zero_add]
      exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_twoEqualPolyW F_int hFdeg))
    have hdY1 : P_Y1.natDegree ≤ 2 * d := by
      refine (natDegree_mul_le).trans ?_; simp only [natDegree_C, zero_add]
      have haux : ∀ l : List P1, ((l.map fun p => ev1HomPolyW cN cD d p * ev1HomPolyW cN cD d p).sum).natDegree ≤ 2 * d := by
        intro l; induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          refine (natDegree_add_le _ _).trans (max_le ?_ ih)
          have := natDegree_mul_le (p := ev1HomPolyW cN cD d p) (q := ev1HomPolyW cN cD d p)
          have := natDegree_ev1HomPolyW cN cD d p; omega
      exact haux Y1_uni
    have hdY2 : P_Y2.natDegree ≤ 2 * d := by
      have haux : ∀ l : List P1, ((l.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum).natDegree ≤ 2 * (d - 1) := by
        intro l; induction l with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.sum_cons]
          refine (natDegree_add_le _ _).trans (max_le ?_ ih)
          have := natDegree_mul_le (p := ev1HomPolyW cN cD (d - 1) q) (q := ev1HomPolyW cN cD (d - 1) q)
          have := natDegree_ev1HomPolyW cN cD (d - 1) q; omega
      have hfac1 : (C ((c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2) * (X + 1)).natDegree ≤ 1 := by
        have hX1 : (X + 1 : Polynomial ℝ).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le (by simp only [natDegree_X, le_refl]) (by simp only [natDegree_one, zero_le]))
        have hm := natDegree_mul_le (p := C ((c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2)) (q := X + 1)
        simp only [natDegree_C, zero_add] at hm; omega
      have hfac2 : (C (cN : ℝ) - C (cD : ℝ) * X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_C, zero_le])
          ((natDegree_mul_le).trans (by simp only [natDegree_C, natDegree_X, zero_add, le_refl])))
      have h1 := natDegree_mul_le (p := C ((c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2) * (X + 1) * (C (cN : ℝ) - C (cD : ℝ) * X))
        (q := (Y2_uni.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum)
      have h2 := natDegree_mul_le (p := C ((c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2) * (X + 1)) (q := C (cN : ℝ) - C (cD : ℝ) * X)
      have h3 := haux Y2_uni
      dsimp only [P_Y2]
      omega
    have hdR : P_R.natDegree ≤ 2 * d := by
      refine (natDegree_mul_le).trans ?_; simp only [natDegree_C, zero_add]
      exact natDegree_ev1HomPolyW cN cD (2 * d) R_uni
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le hdF hdY1)) hdY2)) hdR)
  have hP0 : P = 0 := by
    refine poly_eq_zero_of_eval_int_list P (sliceGrid d) (sliceGrid_nodup d)
      (fun _ => by rw [sliceGrid_length]; omega) ?_
    intro w0 hw0
    have heqZ := decide_eq_true_eq.mp (List.all_eq_true.mp hpts w0 hw0)
    have heqR := congrArg (Int.cast : ℤ → ℝ) heqZ
    have htwoZ : ((twoEqualPolyZ F_int w0 : ℤ) : ℝ) = (twoEqualPolyW F_int).eval (w0 : ℝ) := by
      have haux : ∀ l : List (ℕ × ℤ × List ℤ),
          ((twoEqualPolyZ l w0 : ℤ) : ℝ) = (twoEqualPolyW l).eval (w0 : ℝ) := by
        intro l; rw [eval_twoEqualPolyW]
        induction l with
        | nil => simp [twoEqualPolyZ]
        | cons f fs ih =>
          simp only [twoEqualPolyZ, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
          rw [ih]; congr 1
          split_ifs
          · simp [cast_evalListZ, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
          · simp [cast_evalListZ, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_one]
      exact haux F_int
    have hY1Z : ∀ (l : List P1), (∀ p ∈ l, p.length ≤ d + 1) →
        (((l.map fun p => let v := ev1HomZ (2 * cD * w0 - m) s d p; v * v).sum : ℤ) : ℝ) =
        ((l.map fun p => ev1HomPolyW cN cD d p * ev1HomPolyW cN cD d p).sum).eval (w0 : ℝ) := by
      intro l hl; induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, eval_add, eval_mul]
        rw [ih (fun q hq => hl q (by simp [hq]))]
        have hp := hl p (by simp)
        rw [cast_ev1HomZ (2 * cD * w0 - m) s (ne_of_gt hs_posR) d p hp,
            eval_ev1HomPolyW cN cD (ne_of_gt hs_posR) d p hp (w0 : ℝ)]
        dsimp only [s, m]; push_cast; rfl
    have hY2Z : ∀ (l : List P1), (∀ q ∈ l, q.length ≤ d) →
        (((l.map fun q => let v := ev1HomZ (2 * cD * w0 - m) s (d - 1) q; v * v).sum : ℤ) : ℝ) =
        ((l.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum).eval (w0 : ℝ) := by
      intro l hl; induction l with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, eval_add, eval_mul]
        rw [ih (fun r hr => hl r (by simp [hr]))]
        have hq : q.length ≤ (d - 1) + 1 := by have := hl q (by simp); omega
        rw [cast_ev1HomZ (2 * cD * w0 - m) s (ne_of_gt hs_posR) (d - 1) q hq,
            eval_ev1HomPolyW cN cD (ne_of_gt hs_posR) (d - 1) q hq (w0 : ℝ)]
        dsimp only [s, m]; push_cast; rfl
    have hRZ : ((ev1HomZ (2 * cD * w0 - m) s (2 * d) R_uni : ℤ) : ℝ) =
        (ev1HomPolyW cN cD (2 * d) R_uni).eval (w0 : ℝ) := by
      rw [cast_ev1HomZ (2 * cD * w0 - m) s (ne_of_gt hs_posR) (2 * d) R_uni hR_len,
          eval_ev1HomPolyW cN cD (ne_of_gt hs_posR) (2 * d) R_uni hR_len (w0 : ℝ)]
      dsimp only [s, m]; push_cast; rfl
    simp only [P, P_F, P_Y1, P_Y2, P_R, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one]
    rw [← htwoZ, ← hY1Z Y1_uni (fun p hp => decide_eq_true_eq.mp (List.all_eq_true.mp hY1_len p hp)),
        ← hY2Z Y2_uni (fun q hq => decide_eq_true_eq.mp (List.all_eq_true.mp hY2_len q hq)), ← hRZ]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_one] at heqR
    linarith
  -- Evaluate `P = 0` at `w ∈ [-1, cN / cD]`!
  have hPw := congrArg (Polynomial.eval w) hP0
  simp only [P, P_F, P_Y1, P_Y2, P_R, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero] at hPw
  -- Nonnegativity of SOS terms `Y1` and `Y2`:
  have hY1_nn : 0 ≤ ((Y1_uni.map fun p => ev1HomPolyW cN cD d p * ev1HomPolyW cN cD d p).sum).eval w := by
    have haux : ∀ l : List P1, 0 ≤ ((l.map fun p => ev1HomPolyW cN cD d p * ev1HomPolyW cN cD d p).sum).eval w := by
      intro l; induction l with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, eval_add, eval_mul]; exact add_nonneg (mul_self_nonneg _) ih
    exact haux Y1_uni
  have hY2_nn : 0 ≤ ((Y2_uni.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum).eval w := by
    have haux : ∀ l : List P1, 0 ≤ ((l.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum).eval w := by
      intro l; induction l with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons, eval_add, eval_mul]; exact add_nonneg (mul_self_nonneg _) ih
    exact haux Y2_uni
  have hw_fac : 0 ≤ (w + 1) * ((cN : ℝ) - (cD : ℝ) * w) := by
    have h1 : 0 ≤ w + 1 := by linarith
    have h2 : 0 ≤ (cN : ℝ) - (cD : ℝ) * w := by
      have := (le_div_iff₀ hcD_pos).mp hw2; linarith
    exact mul_nonneg h1 h2
  -- Bound `R_uni(ξ) ≤ norm1 R_uni` since `|ξ| ≤ 1` for `w ∈ [-1, cN / cD]`!
  set ξ : ℝ := (2 * (cD : ℝ) * w - ((cN - cD : ℤ) : ℝ)) / ((cN + cD : ℤ) : ℝ)
  have hξ : |ξ| ≤ 1 := by
    rw [abs_le]
    have hmul := (le_div_iff₀ hcD_pos).mp hw2
    constructor
    · rw [le_div_iff₀ hs_posR]; push_cast [s]; nlinarith
    · rw [div_le_iff₀ hs_posR]; push_cast [s]; linarith
  have hR_le : (ev1HomPolyW cN cD (2 * d) R_uni).eval w ≤ (s : ℝ) ^ (2 * d) * (norm1 R_uni : ℝ) := by
    rw [eval_ev1HomPolyW cN cD (ne_of_gt hs_posR) (2 * d) R_uni hR_len w]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_ev1_le R_uni hξ)) (by positivity)
  -- Connect `(twoEqualPolyW F_int).eval w` to `DF^3 * ∑ twoEqualKernel`:
  have htwo_eq : (twoEqualPolyW F_int).eval w = (DF : ℝ) ^ 3 *
      ((F_int.attach.map fun ⟨f, _⟩ =>
        ((f.2.1 : ℝ) / (DF : ℝ)) * twoEqualKernel f.1 f.2.2.length
          (fun i => (f.2.2.get i : ℝ) / (DF : ℝ)) w).sum) := by
    rw [eval_twoEqualPolyW]
    have haux : ∀ (l : List (ℕ × ℤ × List ℤ)),
        (l.map fun f =>
          let fw := ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 w
          if f.1 = 0 then (f.2.1 : ℝ) * (fw * fw + 2 * (f.2.2.sum : ℝ) * fw)
          else (f.2.1 : ℝ) * ((1 - w ^ 2) ^ f.1 * (fw * fw))).sum =
        (DF : ℝ) ^ 3 * (l.map fun f =>
          ((f.2.1 : ℝ) / (DF : ℝ)) * twoEqualKernel f.1 f.2.2.length
            (fun i => (f.2.2.get i : ℝ) / (DF : ℝ)) w).sum := by
      intro l; induction l with
      | nil => simp
      | cons f fs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [mul_add, ih]
        have hDF_ne : (DF : ℝ) ≠ 0 := ne_of_gt hDF_pos
        have hsum_v : ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) = (f.2.2.sum : ℝ) := by
          clear ih; rcases f with ⟨_, _, vs⟩; dsimp only
          induction vs with
          | nil => simp
          | cons a as _ => simp [Fin.sum_univ_succ]
        have hfv : ∑ i : Fin f.2.2.length, ((f.2.2.get i : ℝ) / (DF : ℝ)) * chebT i.1 w =
            (∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 w) / (DF : ℝ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        have hfv1 : ∑ i : Fin f.2.2.length, ((f.2.2.get i : ℝ) / (DF : ℝ)) = (f.2.2.sum : ℝ) / (DF : ℝ) := by
          rw [div_eq_mul_inv, ← hsum_v, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        unfold twoEqualKernel; dsimp only
        split_ifs
        · rw [hfv, hfv1]; field_simp [hDF_ne]
        · rw [hfv]; field_simp [hDF_ne]
    rw [haux F_int]
    congr 2
    rw [List.map_attach_eq_pmap]
    exact (List.pmap_eq_map _).symm
  -- Combine into the final inequality!
  have hY_tot_nn : 0 ≤ (c2d : ℝ) * (DF : ℝ) ^ 3 * (cD : ℝ) *
      ((Y1_uni.map fun p => ev1HomPolyW cN cD d p * ev1HomPolyW cN cD d p).sum).eval w +
      (c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2 * (w + 1) * ((cN : ℝ) - (cD : ℝ) * w) *
      ((Y2_uni.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum).eval w := by
    have h1 : 0 ≤ (c2d : ℝ) * (DF : ℝ) ^ 3 * (cD : ℝ) *
        ((Y1_uni.map fun p => ev1HomPolyW cN cD d p * ev1HomPolyW cN cD d p).sum).eval w :=
      mul_nonneg (by positivity) hY1_nn
    have h2 : 0 ≤ (c2d : ℝ) * (DF : ℝ) ^ 3 * (s : ℝ) ^ 2 * ((w + 1) * ((cN : ℝ) - (cD : ℝ) * w)) *
        ((Y2_uni.map fun q => ev1HomPolyW cN cD (d - 1) q * ev1HomPolyW cN cD (d - 1) q).sum).eval w :=
      mul_nonneg (mul_nonneg (by positivity) hw_fac) hY2_nn
    linarith
  have hmain : (c2d : ℝ) * (cD : ℝ) * (S_uni : ℝ) ^ 2 * (s : ℝ) ^ (2 * d) * ((DF : ℝ) ^ 3 + (twoEqualPolyW F_int).eval w) ≤
      (cD : ℝ) * ((s : ℝ) ^ (2 * d) * (norm1 R_uni : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hR_le (le_of_lt hcD_pos)
    linarith
  rw [htwo_eq] at hmain
  have hc2d_eq : (c2d : ℝ) = ((2 * cD : ℤ) : ℝ) ^ (2 * d) := by dsimp [c2d]; push_cast; rfl
  rw [le_div_iff₀ (by rw [← hc2d_eq]; positivity)]
  have hfact : (cD : ℝ) * (s : ℝ) ^ (2 * d) *
      ((1 + (F_int.attach.map fun ⟨f, _⟩ => ((f.2.1 : ℝ) / (DF : ℝ)) *
        twoEqualKernel f.1 f.2.2.length (fun i => (f.2.2.get i : ℝ) / (DF : ℝ)) w).sum) *
        ((DF : ℝ) ^ 3 * ((2 * cD : ℤ) : ℝ) ^ (2 * d) * (S_uni : ℝ) ^ 2)) ≤
      (cD : ℝ) * (s : ℝ) ^ (2 * d) * (norm1 R_uni : ℝ) := by
    rw [← hc2d_eq]; linarith
  exact le_of_mul_le_mul_left hfact (by positivity)

/-! ## Section 7: Complete Certificate Check & Master Soundness Theorem -/

/-- Complete boolean verifier for a `BVIntCert`, settled by `decide +kernel`! -/
def checkBVIntCert (cert : BVIntCert) : Bool :=
  let cPhi_raw : ℤ := 524288 * cert.cD ^ 3 * cert.S_tri ^ 2
  let cSOS_raw : ℤ := 3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d
  let cPhi : ℤ := cPhi_raw / cert.g_tri
  let cSOS : ℤ := cSOS_raw / cert.g_tri
  let D_tri : ℤ := cPhi * cSOS_raw
  let D_uni : ℤ := cert.DF ^ 3 * (2 * cert.cD) ^ (2 * cert.d) * cert.S_uni ^ 2
  let DF3 : ℤ := cert.DF ^ 3
  -- Domain & parameter sanity
  decide (2 ≤ cert.N) && decide (1 ≤ cert.d) &&
  decide (0 < cert.cD) && decide (cert.cD ≤ 2 * cert.cN) &&
  decide (1000 * cert.cN ≤ 645 * cert.cD) &&
  decide (0 < cert.DF) && decide (0 < cert.S_tri) && decide (0 < cert.S_uni) &&
  decide (0 < cert.g_tri) && decide (cPhi * cert.g_tri = cPhi_raw) && decide (cSOS * cert.g_tri = cSOS_raw) &&
  -- Check 1: `symThreePolyZ F_int = Phi3_e`
  checkPhi3Uvt cert.d cert.F_int cert.Phi3_e &&
  -- Check 2: `8^d * Phi3_e(box) = Phi3_xyz`
  checkPhi3Box cert.d cert.kB_box cert.n_box cert.Phi3_e cert.Phi3_xyz &&
  -- Check 3: `cPhi * Phi3_xyz + cSOS * sosPolyC = R_tri`
  checkTriSOS cert.cN cert.cD cPhi cSOS cert.kB_tri cert.n_tri cert.Phi3_xyz cert.sos_tri cert.R_tri &&
  -- Check 4: univariate SOS on `[-1, cN / cD]`
  checkUniSOS cert.d cert.cN cert.cD cert.DF cert.S_uni cert.F_int cert.Y1_uni cert.Y2_uni cert.R_uni &&
  -- Check 5: `1 + diagPolyZ / DF^3 + (N-1)*norm1(R_uni)/D_uni + (N-1)*(N-2)*norm3(R_tri)/D_tri < N`
  -- Cross-multiplied by `DF3 * D_uni * D_tri > 0`:
  decide ((DF3 + diagPolyZ cert.F_int) * D_uni * D_tri
    + ((cert.N : ℤ) - 1) * norm1 cert.R_uni * DF3 * D_tri
    + ((cert.N : ℤ) - 1) * ((cert.N : ℤ) - 2) * norm3 cert.R_tri * DF3 * D_uni
    < (cert.N : ℤ) * DF3 * D_uni * D_tri)

/-- **Master Soundness Theorem (`bv_int_cert_sound`):**
    If `checkBVIntCert cert = true` (proved purely by `decide +kernel`), then EVERY `cert.N`-point
    configuration on `S²` has a distinct pair with inner product strictly greater than `cert.cN / cert.cD`! -/
theorem bv_int_cert_sound (cert : BVIntCert) (h : checkBVIntCert cert = true)
    (pts : Fin cert.N → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin cert.N, i ≠ j ∧ (cert.cN : ℝ) / (cert.cD : ℝ) < dot3 (pts i) (pts j) := by
  simp only [checkBVIntCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN2, hd1⟩, hcD⟩, hcLo⟩, hcHi⟩, hDF⟩, hStri⟩, hSuni⟩, hgPos⟩, hcPhiEq⟩, hcSOSEq⟩, hC1⟩, hC2⟩, hC3⟩, hC4⟩, hC5⟩ := h
  have hwt : ∀ f ∈ cert.F_int, 0 ≤ f.2.1 := by
    intro f hf
    simp only [checkPhi3Uvt, checkPhi3UvtMeta, Bool.and_eq_true] at hC1
    have h1 := List.all_eq_true.mp hC1.1.1 f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1
  let factors : List Factor3 :=
    cert.F_int.attach.map fun ⟨f, hf⟩ =>
      { k := f.1
        r := f.2.2.length
        wt := (f.2.1 : ℝ) / (cert.DF : ℝ)
        wt_nonneg := div_nonneg (by exact_mod_cast hwt f hf) (by exact_mod_cast le_of_lt hDF)
        v := fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ) }
  set cPhi_raw : ℤ := 524288 * cert.cD ^ 3 * cert.S_tri ^ 2
  set cSOS_raw : ℤ := 3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d
  set cPhi : ℤ := cPhi_raw / cert.g_tri
  set cSOS : ℤ := cSOS_raw / cert.g_tri
  set D_tri : ℤ := cPhi * cSOS_raw
  set D_uni : ℤ := cert.DF ^ 3 * (2 * cert.cD) ^ (2 * cert.d) * cert.S_uni ^ 2
  set DF3 : ℤ := cert.DF ^ 3
  have hcD_pos : (0 : ℝ) < (cert.cD : ℝ) := by exact_mod_cast hcD
  have hDF_pos : (0 : ℝ) < (cert.DF : ℝ) := by exact_mod_cast hDF
  have hDF_ne : (cert.DF : ℝ) ≠ 0 := ne_of_gt hDF_pos
  have hg_posR : (0 : ℝ) < (cert.g_tri : ℝ) := by exact_mod_cast hgPos
  have hcPhi_raw_pos : (0 : ℝ) < (cPhi_raw : ℝ) := by dsimp [cPhi_raw]; push_cast; positivity
  have hcSOS_raw_pos : (0 : ℝ) < (cSOS_raw : ℝ) := by dsimp [cSOS_raw]; push_cast; positivity
  have hcPhi_pos : (0 : ℝ) < (cPhi : ℝ) := by
    have hmul : (cPhi : ℝ) * (cert.g_tri : ℝ) = (cPhi_raw : ℝ) := by exact_mod_cast hcPhiEq
    nlinarith
  have hcSOS_pos : (0 : ℝ) < (cSOS : ℝ) := by
    have hmul : (cSOS : ℝ) * (cert.g_tri : ℝ) = (cSOS_raw : ℝ) := by exact_mod_cast hcSOSEq
    nlinarith
  have hDtri_pos : (0 : ℝ) < (D_tri : ℝ) := by dsimp [D_tri]; push_cast; exact mul_pos hcPhi_pos hcSOS_raw_pos
  have hDuni_pos : (0 : ℝ) < (D_uni : ℝ) := by dsimp [D_uni]; push_cast; positivity
  have hDF3_pos : (0 : ℝ) < (DF3 : ℝ) := by dsimp [DF3]; push_cast; positivity
  refine bv_three_point_bound_slack hN2 ((cert.cN : ℝ) / (cert.cD : ℝ))
    ((norm1 cert.R_uni : ℝ) / (D_uni : ℝ)) ((norm3 cert.R_tri : ℝ) / (D_tri : ℝ))
    [] (by simp) factors ?_ ?_ ?_ pts hs
  · -- Univariate bound `huni`
    intro w hw1 hw2
    simp only [List.map_nil, List.sum_nil, add_zero]
    have huni := checkUniSOS_sound hC4 hDF hw1 hw2
    have hmap : (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v w) =
        cert.F_int.attach.map fun ⟨f, _⟩ =>
          ((f.2.1 : ℝ) / (cert.DF : ℝ)) * twoEqualKernel f.1 f.2.2.length
            (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ)) w := by
      simp only [factors, List.map_map]; rfl
    rw [hmap]
    have hDuni_cast : (D_uni : ℝ) = (cert.DF : ℝ) ^ 3 * ((2 * cert.cD : ℤ) : ℝ) ^ (2 * cert.d) * (cert.S_uni : ℝ) ^ 2 := by
      dsimp [D_uni]; push_cast; ring
    rw [hDuni_cast]; exact huni
  · -- Trivariate bound `htri`
    intro u v t hu1 hu2 hv1 hv2 ht1 ht2 hgram hsum3
    have hc1R : (1 : ℝ) / 2 ≤ (cert.cN : ℝ) / (cert.cD : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hcD_pos]
      have h : (cert.cD : ℝ) ≤ 2 * (cert.cN : ℝ) := by exact_mod_cast hcLo
      linarith
    have hc2R : (cert.cN : ℝ) / (cert.cD : ℝ) ≤ 645 / 1000 := by
      rw [div_le_div_iff₀ hcD_pos (by norm_num)]
      have h : 1000 * (cert.cN : ℝ) ≤ 645 * (cert.cD : ℝ) := by exact_mod_cast hcHi
      linarith
    obtain ⟨hX, hY, hZ⟩ := delta_box_bounds hc1R hc2R hu1 hu2 hv1 hv2 ht1 ht2 hsum3
    set e1 := u + v + t; set e2 := u * v + v * t + t * u; set e3 := u * v * t
    set X := (4 * e1 - 1) / 7; set Y := (8 * e2 - 1) / 9; set Z := (8 * e3 - 1) / 5
    -- Link `3 * DF^3 * ∑ factors = symThreePolyR`
    have hsym_eq : (3 : ℝ) * (cert.DF : ℝ) ^ 3 *
        (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v u v t).sum =
        symThreePolyR cert.F_int u v t := by
      have haux : ∀ (l : List (ℕ × ℤ × List ℤ)),
          (3 : ℝ) * (cert.DF : ℝ) ^ 3 * (l.map fun f =>
            ((f.2.1 : ℝ) / (cert.DF : ℝ)) * symThreeKernel f.1 f.2.2.length
              (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ)) u v t).sum =
          symThreePolyR l u v t := by
        intro l; induction l with
        | nil => simp [symThreePolyR]
        | cons f fs ih =>
          simp only [symThreePolyR, List.map_cons, List.sum_cons]
          rw [mul_add, ih]; congr 1
          have hf_ev : ∀ x : ℝ, ∑ i : Fin f.2.2.length, ((f.2.2.get i : ℝ) / (cert.DF : ℝ)) * chebT i.1 x =
              (∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) * chebT i.1 x) / (cert.DF : ℝ) := by
            intro x; rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          unfold symThreeKernel; dsimp only
          rw [hf_ev u, hf_ev v, hf_ev t]
          field_simp [hDF_ne]
      have hmap : (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v u v t) =
          cert.F_int.map fun f =>
            ((f.2.1 : ℝ) / (cert.DF : ℝ)) * symThreeKernel f.1 f.2.2.length
              (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ)) u v t := by
        simp only [factors, List.map_map]
        change (cert.F_int.attach.map fun ⟨f, _⟩ =>
          ((f.2.1 : ℝ) / (cert.DF : ℝ)) * symThreeKernel f.1 f.2.2.length
            (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ)) u v t) = _
        rw [List.map_attach_eq_pmap]
        exact List.pmap_eq_map _
      rw [hmap, haux]
    -- Chain Check 1 -> Check 2 -> Check 3!
    have h1 := checkPhi3Uvt_sound hC1 u v t
    have h2 := checkPhi3Box_sound hC2 X Y Z
    have h3 := checkTriSOS_sound hC3 X Y Z
    have hbox_e1 : (1 + 7 * X) / 4 = e1 := by dsimp [X]; ring
    have hbox_e2 : (1 + 9 * Y) / 8 = e2 := by dsimp [Y]; ring
    have hbox_e3 : (1 + 5 * Z) / 8 = e3 := by dsimp [Z]; ring
    rw [hbox_e1, hbox_e2, hbox_e3] at h2
    have hPhi_eq : (D_tri : ℝ) * (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v u v t).sum =
        (cPhi : ℝ) * ev3 cert.Phi3_xyz X Y Z := by
      have hD_cast : (D_tri : ℝ) = (cPhi : ℝ) * ((8 : ℝ) ^ cert.d * ((3 : ℝ) * (cert.DF : ℝ) ^ 3)) := by
        dsimp [D_tri, cSOS_raw]; push_cast; ring
      rw [hD_cast, mul_assoc, mul_assoc, hsym_eq, h1, h2]
    have hsos_nn : 0 ≤ (cSOS : ℝ) * ev3 (sosPolyC cert.cN cert.cD cert.sos_tri) X Y Z :=
      mul_nonneg (le_of_lt hcSOS_pos) (ev3_sosPolyC_nonneg hcD hu1 hu2 hv1 hv2 ht1 ht2 hgram cert.sos_tri)
    have hR_le : ev3 cert.R_tri X Y Z ≤ (norm3 cert.R_tri : ℝ) :=
      (le_abs_self _).trans (abs_ev3_le cert.R_tri hX hY hZ)
    rw [le_div_iff₀ hDtri_pos]
    linarith
  · -- Strict bound `hbound`
    simp only [List.map_nil, List.sum_nil, add_zero]
    have hdiag_eq : (DF3 : ℝ) * (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum =
        (diagPolyZ cert.F_int : ℝ) := by
      have haux : ∀ (l : List (ℕ × ℤ × List ℤ)),
          (cert.DF : ℝ) ^ 3 * (l.map fun f =>
            ((f.2.1 : ℝ) / (cert.DF : ℝ)) * diagKernel f.1 f.2.2.length
              (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ))).sum =
          (diagPolyZ l : ℝ) := by
        intro l; induction l with
        | nil => simp [diagPolyZ]
        | cons f fs ih =>
          simp only [diagPolyZ, List.map_cons, List.sum_cons, mul_add, Int.cast_add]
          rw [ih]; congr 1
          have hsum_v : ∑ i : Fin f.2.2.length, ((f.2.2.get i : ℝ) / (cert.DF : ℝ)) = (f.2.2.sum : ℝ) / (cert.DF : ℝ) := by
            have h1 : ∑ i : Fin f.2.2.length, (f.2.2.get i : ℝ) = (f.2.2.sum : ℝ) := by
              clear ih; rcases f with ⟨_, _, vs⟩; dsimp only
              induction vs with | nil => simp | cons a as _ => simp [Fin.sum_univ_succ]
            rw [div_eq_mul_inv, ← h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          unfold diagKernel
          split_ifs with hk0
          · rw [hsum_v]; push_cast; field_simp [hDF_ne]
          · simp
      have hmap : (factors.map fun f => f.wt * diagKernel f.k f.r f.v) =
          cert.F_int.map fun f =>
            ((f.2.1 : ℝ) / (cert.DF : ℝ)) * diagKernel f.1 f.2.2.length
              (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ)) := by
        simp only [factors, List.map_map]
        change (cert.F_int.attach.map fun ⟨f, _⟩ =>
          ((f.2.1 : ℝ) / (cert.DF : ℝ)) * diagKernel f.1 f.2.2.length
            (fun i => (f.2.2.get i : ℝ) / (cert.DF : ℝ))) = _
        rw [List.map_attach_eq_pmap]
        exact List.pmap_eq_map _
      rw [hmap]; dsimp [DF3]; push_cast; exact haux cert.F_int
    have hC5R : ((DF3 : ℝ) + (diagPolyZ cert.F_int : ℝ)) * (D_uni : ℝ) * (D_tri : ℝ)
        + ((cert.N : ℝ) - 1) * (norm1 cert.R_uni : ℝ) * (DF3 : ℝ) * (D_tri : ℝ)
        + ((cert.N : ℝ) - 1) * ((cert.N : ℝ) - 2) * (norm3 cert.R_tri : ℝ) * (DF3 : ℝ) * (D_uni : ℝ)
        < (cert.N : ℝ) * (DF3 : ℝ) * (D_uni : ℝ) * (D_tri : ℝ) := by
      exact_mod_cast hC5
    have hprod_pos : (0 : ℝ) < (DF3 : ℝ) * (D_uni : ℝ) * (D_tri : ℝ) := by positivity
    have hmul : (DF3 : ℝ) * (D_uni : ℝ) * (D_tri : ℝ) *
        (1 + (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
          + ((cert.N : ℝ) - 1) * ((norm1 cert.R_uni : ℝ) / (D_uni : ℝ))
          + ((cert.N : ℝ) - 1) * ((cert.N : ℝ) - 2) * ((norm3 cert.R_tri : ℝ) / (D_tri : ℝ)))
        < (DF3 : ℝ) * (D_uni : ℝ) * (D_tri : ℝ) * (cert.N : ℝ) := by
      have hDuni_ne : (D_uni : ℝ) ≠ 0 := ne_of_gt hDuni_pos
      have hDtri_ne : (D_tri : ℝ) ≠ 0 := ne_of_gt hDtri_pos
      have hLHS : (DF3 : ℝ) * (D_uni : ℝ) * (D_tri : ℝ) *
          (1 + (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
            + ((cert.N : ℝ) - 1) * ((norm1 cert.R_uni : ℝ) / (D_uni : ℝ))
            + ((cert.N : ℝ) - 1) * ((cert.N : ℝ) - 2) * ((norm3 cert.R_tri : ℝ) / (D_tri : ℝ))) =
          ((DF3 : ℝ) + (DF3 : ℝ) * (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum) * (D_uni : ℝ) * (D_tri : ℝ)
          + ((cert.N : ℝ) - 1) * (norm1 cert.R_uni : ℝ) * (DF3 : ℝ) * (D_tri : ℝ)
          + ((cert.N : ℝ) - 1) * ((cert.N : ℝ) - 2) * (norm3 cert.R_tri : ℝ) * (DF3 : ℝ) * (D_uni : ℝ) := by
        field_simp [hDuni_ne, hDtri_ne]
      rw [hLHS, hdiag_eq]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hprod_pos)

/-- Helper to assemble `checkBVIntCert cert = true` from independently checked sub-goals
    (Check 0+5 meta, Check 1, Check 2, Check 3 meta + per-slice, Check 4) for fast parallel
    kernel replay and low peak RSS. -/
lemma checkBVIntCert_of_parts (cert : BVIntCert)
    (hMeta : (let cPhi_raw : ℤ := 524288 * cert.cD ^ 3 * cert.S_tri ^ 2
      let cSOS_raw : ℤ := 3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d
      let cPhi : ℤ := cPhi_raw / cert.g_tri
      let cSOS : ℤ := cSOS_raw / cert.g_tri
      decide (2 ≤ cert.N) && decide (1 ≤ cert.d) &&
      decide (0 < cert.cD) && decide (cert.cD ≤ 2 * cert.cN) &&
      decide (1000 * cert.cN ≤ 645 * cert.cD) &&
      decide (0 < cert.DF) && decide (0 < cert.S_tri) && decide (0 < cert.S_uni) &&
      decide (0 < cert.g_tri) && decide (cPhi * cert.g_tri = cPhi_raw) && decide (cSOS * cert.g_tri = cSOS_raw)) = true)
    (hC1 : checkPhi3Uvt cert.d cert.F_int cert.Phi3_e = true)
    (hC2 : checkPhi3Box cert.d cert.kB_box cert.n_box cert.Phi3_e cert.Phi3_xyz = true)
    (hC3m : checkTriSOSMeta cert.cN cert.cD ((524288 * cert.cD ^ 3 * cert.S_tri ^ 2) / cert.g_tri)
      ((3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d) / cert.g_tri) cert.kB_tri cert.n_tri cert.Phi3_xyz cert.sos_tri cert.R_tri = true)
    (hC3s : ∀ z ∈ sliceGrid (max (max cert.Phi3_xyz.length (sosLenC cert.cN cert.cD cert.sos_tri)) cert.R_tri.length / 2 + 1),
      checkTriSOSSlice cert.cN cert.cD ((524288 * cert.cD ^ 3 * cert.S_tri ^ 2) / cert.g_tri)
        ((3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d) / cert.g_tri) cert.kB_tri cert.n_tri cert.Phi3_xyz cert.sos_tri cert.R_tri z = true)
    (hC4 : checkUniSOS cert.d cert.cN cert.cD cert.DF cert.S_uni cert.F_int cert.Y1_uni cert.Y2_uni cert.R_uni = true)
    (hC5 : (let cPhi_raw : ℤ := 524288 * cert.cD ^ 3 * cert.S_tri ^ 2
            let cSOS_raw : ℤ := 3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d
            let cPhi : ℤ := cPhi_raw / cert.g_tri
            let D_tri : ℤ := cPhi * cSOS_raw
            let D_uni : ℤ := cert.DF ^ 3 * (2 * cert.cD) ^ (2 * cert.d) * cert.S_uni ^ 2
            let DF3 : ℤ := cert.DF ^ 3
            decide ((DF3 + diagPolyZ cert.F_int) * D_uni * D_tri
              + ((cert.N : ℤ) - 1) * norm1 cert.R_uni * DF3 * D_tri
              + ((cert.N : ℤ) - 1) * ((cert.N : ℤ) - 2) * norm3 cert.R_tri * DF3 * D_uni
              < (cert.N : ℤ) * DF3 * D_uni * D_tri)) = true) :
    checkBVIntCert cert = true := by
  have hC3 : checkTriSOS cert.cN cert.cD ((524288 * cert.cD ^ 3 * cert.S_tri ^ 2) / cert.g_tri)
      ((3 * cert.DF ^ 3 * (8 : ℤ) ^ cert.d) / cert.g_tri) cert.kB_tri cert.n_tri cert.Phi3_xyz cert.sos_tri cert.R_tri = true :=
    checkTriSOS_of_parts hC3m (List.all_eq_true.mpr hC3s)
  unfold checkBVIntCert
  simp only [Bool.and_eq_true] at hMeta ⊢
  exact ⟨⟨⟨⟨⟨hMeta, hC1⟩, hC2⟩, hC3⟩, hC4⟩, hC5⟩

lemma checkBVIntCert_of_parts_Z (C : BVIntCert)
    (hmeta : (let cPhi_raw : ℤ := 524288 * C.cD ^ 3 * C.S_tri ^ 2
              let cSOS_raw : ℤ := 3 * C.DF ^ 3 * (8 : ℤ) ^ C.d
              let cPhi : ℤ := cPhi_raw / C.g_tri
              let cSOS : ℤ := cSOS_raw / C.g_tri
              decide (2 ≤ C.N) && decide (1 ≤ C.d) &&
              decide (0 < C.cD) && decide (C.cD ≤ 2 * C.cN) &&
              decide (1000 * C.cN ≤ 645 * C.cD) &&
              decide (0 < C.DF) && decide (0 < C.S_tri) && decide (0 < C.S_uni) &&
              decide (0 < C.g_tri) && decide (cPhi * C.g_tri = cPhi_raw) && decide (cSOS * C.g_tri = cSOS_raw)) = true)
    (h1 : checkPhi3Uvt C.d C.F_int C.Phi3_e = true)
    (h2 : checkPhi3Box C.d C.kB_box C.n_box C.Phi3_e C.Phi3_xyz = true)
    (h3m : checkTriSOSMeta C.cN C.cD ((524288 * C.cD ^ 3 * C.S_tri ^ 2) / C.g_tri)
            ((3 * C.DF ^ 3 * (8 : ℤ) ^ C.d) / C.g_tri) C.kB_tri C.n_tri C.Phi3_xyz C.sos_tri C.R_tri = true)
    (h3s : ∀ z ∈ sliceGrid (max (max C.Phi3_xyz.length (sosLenC C.cN C.cD C.sos_tri)) C.R_tri.length / 2 + 1),
            ((524288 * C.cD ^ 3 * C.S_tri ^ 2) / C.g_tri) *
              evZ3 ((2 ^ C.kB_tri : ℕ) : ℤ) (((2 ^ C.kB_tri : ℕ) : ℤ) ^ C.n_tri) z C.Phi3_xyz +
            ((3 * C.DF ^ 3 * (8 : ℤ) ^ C.d) / C.g_tri) *
              sosZC C.cN C.cD ((2 ^ C.kB_tri : ℕ) : ℤ) (((2 ^ C.kB_tri : ℕ) : ℤ) ^ C.n_tri) z C.sos_tri =
            evZ3 ((2 ^ C.kB_tri : ℕ) : ℤ) (((2 ^ C.kB_tri : ℕ) : ℤ) ^ C.n_tri) z C.R_tri)
    (h4 : checkUniSOS C.d C.cN C.cD C.DF C.S_uni C.F_int C.Y1_uni C.Y2_uni C.R_uni = true)
    (h5 : (let cPhi_raw : ℤ := 524288 * C.cD ^ 3 * C.S_tri ^ 2
           let cSOS_raw : ℤ := 3 * C.DF ^ 3 * (8 : ℤ) ^ C.d
           let cPhi : ℤ := cPhi_raw / C.g_tri
           let D_tri : ℤ := cPhi * cSOS_raw
           let D_uni : ℤ := C.DF ^ 3 * (2 * C.cD) ^ (2 * C.d) * C.S_uni ^ 2
           let DF3 : ℤ := C.DF ^ 3
           decide ((DF3 + diagPolyZ C.F_int) * D_uni * D_tri
             + ((C.N : ℤ) - 1) * norm1 C.R_uni * DF3 * D_tri
             + ((C.N : ℤ) - 1) * ((C.N : ℤ) - 2) * norm3 C.R_tri * DF3 * D_uni
             < (C.N : ℤ) * DF3 * D_uni * D_tri)) = true) :
    checkBVIntCert C = true := by
  unfold checkBVIntCert
  have h3 : checkTriSOS C.cN C.cD ((524288 * C.cD ^ 3 * C.S_tri ^ 2) / C.g_tri)
      ((3 * C.DF ^ 3 * (8 : ℤ) ^ C.d) / C.g_tri) C.kB_tri C.n_tri C.Phi3_xyz C.sos_tri C.R_tri = true :=
    checkTriSOS_of_parts_Z h3m h3s
  simp only [Bool.and_eq_true] at hmeta ⊢
  exact ⟨⟨⟨⟨⟨hmeta, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

end TammesBV

end

