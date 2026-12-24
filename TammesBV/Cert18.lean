/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Cert18U
public import TammesBV.Cert18S0
public import TammesBV.Cert18S1
public import TammesBV.Cert18S2
public import TammesBV.Cert18S3
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace TammesBV

private lemma cert18_meta :
    (let cPhi_raw : ℤ := 524288 * cert18.cD ^ 3 * cert18.S_tri ^ 2
     let cSOS_raw : ℤ := 3 * cert18.DF ^ 3 * (8 : ℤ) ^ cert18.d
     let cPhi : ℤ := cPhi_raw / cert18.g_tri
     let cSOS : ℤ := cSOS_raw / cert18.g_tri
     decide (2 ≤ cert18.N) && decide (1 ≤ cert18.d) &&
     decide (0 < cert18.cD) && decide (cert18.cD ≤ 2 * cert18.cN) &&
     decide (1000 * cert18.cN ≤ 645 * cert18.cD) &&
     decide (0 < cert18.DF) && decide (0 < cert18.S_tri) && decide (0 < cert18.S_uni) &&
     decide (0 < cert18.g_tri) && decide (cPhi * cert18.g_tri = cPhi_raw) && decide (cSOS * cert18.g_tri = cSOS_raw)) = true := by
  decide +kernel

private lemma cert18_c2_meta :
    checkPhi3BoxMeta cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz = true := by
  decide +kernel

private lemma cert18_Mbox_eq :
    (mlen3 cert18.Phi3_e + mlenY3 cert18.Phi3_e + 2 * cert18.Phi3_e.length + 3 + cert18.Phi3_xyz.length) / 2 + 1 = 36 := by
  decide +kernel

private lemma cert18_c2_g0 :
    ([(-36 : ℤ), (-35 : ℤ), (-34 : ℤ), (-33 : ℤ), (-32 : ℤ), (-31 : ℤ), (-30 : ℤ), (-29 : ℤ), (-28 : ℤ), (-27 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g1 :
    ([(-26 : ℤ), (-25 : ℤ), (-24 : ℤ), (-23 : ℤ), (-22 : ℤ), (-21 : ℤ), (-20 : ℤ), (-19 : ℤ), (-18 : ℤ), (-17 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g2 :
    ([(-16 : ℤ), (-15 : ℤ), (-14 : ℤ), (-13 : ℤ), (-12 : ℤ), (-11 : ℤ), (-10 : ℤ), (-9 : ℤ), (-8 : ℤ), (-7 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g3 :
    ([(-6 : ℤ), (-5 : ℤ), (-4 : ℤ), (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (0 : ℤ), (1 : ℤ), (2 : ℤ), (3 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g4 :
    ([(4 : ℤ), (5 : ℤ), (6 : ℤ), (7 : ℤ), (8 : ℤ), (9 : ℤ), (10 : ℤ), (11 : ℤ), (12 : ℤ), (13 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g5 :
    ([(14 : ℤ), (15 : ℤ), (16 : ℤ), (17 : ℤ), (18 : ℤ), (19 : ℤ), (20 : ℤ), (21 : ℤ), (22 : ℤ), (23 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g6 :
    ([(24 : ℤ), (25 : ℤ), (26 : ℤ), (27 : ℤ), (28 : ℤ), (29 : ℤ), (30 : ℤ), (31 : ℤ), (32 : ℤ), (33 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2_g7 :
    ([(34 : ℤ), (35 : ℤ), (36 : ℤ)] : List ℤ).all (checkPhi3BoxSlice cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz) = true := by
  decide +kernel

private lemma cert18_c2 :
    checkPhi3Box cert18.d cert18.kB_box cert18.n_box cert18.Phi3_e cert18.Phi3_xyz = true := by
  refine checkPhi3Box_of_parts cert18_c2_meta ?_
  rw [cert18_Mbox_eq]
  intro z hz
  have habs := sliceGrid_abs_le 36 z hz
  rw [abs_le] at habs
  by_cases h0 : z ≤ (-27 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g0 z (by simp; omega)
  by_cases h1 : z ≤ (-17 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g1 z (by simp; omega)
  by_cases h2 : z ≤ (-7 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g2 z (by simp; omega)
  by_cases h3 : z ≤ (3 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g3 z (by simp; omega)
  by_cases h4 : z ≤ (13 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g4 z (by simp; omega)
  by_cases h5 : z ≤ (23 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g5 z (by simp; omega)
  by_cases h6 : z ≤ (33 : ℤ)
  · exact List.all_eq_true.mp cert18_c2_g6 z (by simp; omega)
  · exact List.all_eq_true.mp cert18_c2_g7 z (by simp; omega)

private lemma cert18_c3m :
    checkTriSOSMeta cert18.cN cert18.cD ((524288 * cert18.cD ^ 3 * cert18.S_tri ^ 2) / cert18.g_tri)
      ((3 * cert18.DF ^ 3 * (8 : ℤ) ^ cert18.d) / cert18.g_tri) cert18.kB_tri cert18.n_tri
      cert18.Phi3_xyz cert18.sos_tri cert18.R_tri = true := by
  decide +kernel

private lemma cert18_M_eq :
    max (max cert18.Phi3_xyz.length (sosLenC cert18.cN cert18.cD cert18.sos_tri)) cert18.R_tri.length / 2 + 1 = 8 := by
  decide +kernel

private lemma cert18_c3s :
    ∀ z ∈ sliceGrid (max (max cert18.Phi3_xyz.length (sosLenC cert18.cN cert18.cD cert18.sos_tri)) cert18.R_tri.length / 2 + 1),
      ((524288 * cert18.cD ^ 3 * cert18.S_tri ^ 2) / cert18.g_tri) *
        evZ3 ((2 ^ cert18.kB_tri : ℕ) : ℤ) (((2 ^ cert18.kB_tri : ℕ) : ℤ) ^ cert18.n_tri) z cert18.Phi3_xyz +
      ((3 * cert18.DF ^ 3 * (8 : ℤ) ^ cert18.d) / cert18.g_tri) *
        sosZC cert18.cN cert18.cD ((2 ^ cert18.kB_tri : ℕ) : ℤ) (((2 ^ cert18.kB_tri : ℕ) : ℤ) ^ cert18.n_tri) z cert18.sos_tri =
      evZ3 ((2 ^ cert18.kB_tri : ℕ) : ℤ) (((2 ^ cert18.kB_tri : ℕ) : ℤ) ^ cert18.n_tri) z cert18.R_tri := by
  rw [cert18_M_eq]
  intro z hz
  have hmem : z = -8 ∨ z = -7 ∨ z = -6 ∨ z = -5 ∨ z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨
      z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 := by
    have habs := sliceGrid_abs_le 8 z hz
    rw [abs_le] at habs; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_s_m8
  · exact cert18_s_m7
  · exact cert18_s_m6
  · exact cert18_s_m5
  · exact cert18_s_m4
  · exact cert18_s_m3
  · exact cert18_s_m2
  · exact cert18_s_m1
  · exact cert18_s_0
  · exact cert18_s_p1
  · exact cert18_s_p2
  · exact cert18_s_p3
  · exact cert18_s_p4
  · exact cert18_s_p5
  · exact cert18_s_p6
  · exact cert18_s_p7
  · exact cert18_s_p8

private lemma cert18_c4 :
    checkUniSOS cert18.d cert18.cN cert18.cD cert18.DF cert18.S_uni
      cert18.F_int cert18.Y1_uni cert18.Y2_uni cert18.R_uni = true := by
  decide +kernel

private lemma cert18_c5 :
    (let cPhi_raw : ℤ := 524288 * cert18.cD ^ 3 * cert18.S_tri ^ 2
     let cSOS_raw : ℤ := 3 * cert18.DF ^ 3 * (8 : ℤ) ^ cert18.d
     let cPhi : ℤ := cPhi_raw / cert18.g_tri
     let D_tri : ℤ := cPhi * cSOS_raw
     let D_uni : ℤ := cert18.DF ^ 3 * (2 * cert18.cD) ^ (2 * cert18.d) * cert18.S_uni ^ 2
     let DF3 : ℤ := cert18.DF ^ 3
     decide ((DF3 + diagPolyZ cert18.F_int) * D_uni * D_tri
       + ((cert18.N : ℤ) - 1) * norm1 cert18.R_uni * DF3 * D_tri
       + ((cert18.N : ℤ) - 1) * ((cert18.N : ℤ) - 2) * norm3 cert18.R_tri * DF3 * D_uni
       < (cert18.N : ℤ) * DF3 * D_uni * D_tri)) = true := by
  decide +kernel

lemma cert18_ok : checkBVIntCert cert18 = true :=
  checkBVIntCert_of_parts_Z cert18 cert18_meta cert18_c1 cert18_c2 cert18_c3m cert18_c3s cert18_c4 cert18_c5

/-- **Flagship Tammes `N = 18` Exact Cosine Upper Bound:**
    Every 18-point configuration on the unit sphere `S²` has a distinct pair with inner product
    strictly greater than `643 / 1000 = 0.643`. -/
theorem tammes18_upper_bound_cos (pts : Fin 18 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 18, i ≠ j ∧ (643 : ℝ) / 1000 < dot3 (pts i) (pts j) := by
  have h := bv_int_cert_sound cert18 cert18_ok pts hs
  simpa [cert18] using h

/-- **Flagship Tammes `N = 18` Angular Upper Bound (`< 49.985° < 50°`):**
    Every 18-point configuration on `S²` has a distinct pair at spherical distance strictly
    less than `49.985°` (`arccos(643/1000) ≈ 49.98411° < 49.985° < 50°`), breaking the `50°`
    barrier and strictly beating Xia (Dec 2026, `50.0245°`) and prior Lean 4 records (`50.6542°`). -/
theorem tammes18_upper_bound_deg (pts : Fin 18 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 18, i ≠ j ∧ Real.arccos (dot3 (pts i) (pts j)) < (49985 / 1000 : ℝ) * (Real.pi / 180) := by
  obtain ⟨i, j, hij, hdot⟩ := tammes18_upper_bound_cos pts hs
  refine ⟨i, j, hij, ?_⟩
  set θ : ℝ := (49985 / 1000 : ℝ) * (Real.pi / 180)
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθpi : θ ≤ Real.pi := by dsimp [θ]; linarith
  have hθ_lo : (8724026 / 10000000 : ℝ) < θ := by dsimp [θ]; linarith
  have hcos_le : Real.cos θ ≤ 643 / 1000 := by
    have hmono : Real.cos θ ≤ Real.cos (8724026 / 10000000 : ℝ) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith⟩ ⟨hθ0, hθpi⟩ (le_of_lt hθ_lo)
    have htay := cos_le_taylor8 (by norm_num : (0 : ℝ) ≤ 8724026 / 10000000) (by norm_num)
    have hnum : (1 - (8724026 / 10000000 : ℝ) ^ 2 / 2 + (8724026 / 10000000 : ℝ) ^ 4 / 24
        - (8724026 / 10000000 : ℝ) ^ 6 / 720 + (8724026 / 10000000 : ℝ) ^ 8 / 40320) ≤ 643 / 1000 := by
      norm_num
    linarith
  have hd1 : dot3 (pts i) (pts j) ≤ 1 := by
    have hi := hs i; have hj := hs j
    unfold OnUnitSphere at hi hj
    unfold dot3 at hi hj ⊢
    nlinarith [sq_nonneg ((pts i).1 - (pts j).1), sq_nonneg ((pts i).2.1 - (pts j).2.1),
               sq_nonneg ((pts i).2.2 - (pts j).2.2)]
  exact arccos_lt_of_cos_le hθ0 hθpi hcos_le hdot hd1

end TammesBV

end
