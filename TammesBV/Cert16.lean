/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Cert16U
public import TammesBV.Cert16S0
public import TammesBV.Cert16S1
public import TammesBV.Cert16S2
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace TammesBV

private lemma cert16_meta :
    (let cPhi_raw : ℤ := 524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2
     let cSOS_raw : ℤ := 3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d
     let cPhi : ℤ := cPhi_raw / cert16.g_tri
     let cSOS : ℤ := cSOS_raw / cert16.g_tri
     decide (2 ≤ cert16.N) && decide (1 ≤ cert16.d) &&
     decide (0 < cert16.cD) && decide (cert16.cD ≤ 2 * cert16.cN) &&
     decide (1000 * cert16.cN ≤ 645 * cert16.cD) &&
     decide (0 < cert16.DF) && decide (0 < cert16.S_tri) && decide (0 < cert16.S_uni) &&
     decide (0 < cert16.g_tri) && decide (cPhi * cert16.g_tri = cPhi_raw) && decide (cSOS * cert16.g_tri = cSOS_raw)) = true := by
  decide +kernel

private lemma cert16_c2 :
    checkPhi3Box cert16.d cert16.kB_box cert16.n_box cert16.Phi3_e cert16.Phi3_xyz = true := by
  decide +kernel

private lemma cert16_c3m :
    checkTriSOSMeta cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri)
      ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri
      cert16.Phi3_xyz cert16.sos_tri cert16.R_tri = true := by
  decide +kernel

private lemma cert16_M_eq :
    max (max cert16.Phi3_xyz.length (sosLenC cert16.cN cert16.cD cert16.sos_tri)) cert16.R_tri.length / 2 + 1 = 7 := by
  decide +kernel

private lemma cert16_c3s :
    ∀ z ∈ sliceGrid (max (max cert16.Phi3_xyz.length (sosLenC cert16.cN cert16.cD cert16.sos_tri)) cert16.R_tri.length / 2 + 1),
      checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri)
        ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri
        cert16.Phi3_xyz cert16.sos_tri cert16.R_tri z = true := by
  rw [cert16_M_eq]
  intro z hz
  have hmem : z = -7 ∨ z = -6 ∨ z = -5 ∨ z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨
      z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by
    have habs := sliceGrid_abs_le 7 z hz
    rw [abs_le] at habs; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert16_s_m7
  · exact cert16_s_m6
  · exact cert16_s_m5
  · exact cert16_s_m4
  · exact cert16_s_m3
  · exact cert16_s_m2
  · exact cert16_s_m1
  · exact cert16_s_0
  · exact cert16_s_p1
  · exact cert16_s_p2
  · exact cert16_s_p3
  · exact cert16_s_p4
  · exact cert16_s_p5
  · exact cert16_s_p6
  · exact cert16_s_p7

private lemma cert16_c4 :
    checkUniSOS cert16.d cert16.cN cert16.cD cert16.DF cert16.S_uni
      cert16.F_int cert16.Y1_uni cert16.Y2_uni cert16.R_uni = true := by
  decide +kernel

private lemma cert16_c5 :
    (let cPhi_raw : ℤ := 524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2
     let cSOS_raw : ℤ := 3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d
     let cPhi : ℤ := cPhi_raw / cert16.g_tri
     let D_tri : ℤ := cPhi * cSOS_raw
     let D_uni : ℤ := cert16.DF ^ 3 * (2 * cert16.cD) ^ (2 * cert16.d) * cert16.S_uni ^ 2
     let DF3 : ℤ := cert16.DF ^ 3
     decide ((DF3 + diagPolyZ cert16.F_int) * D_uni * D_tri
       + ((cert16.N : ℤ) - 1) * norm1 cert16.R_uni * DF3 * D_tri
       + ((cert16.N : ℤ) - 1) * ((cert16.N : ℤ) - 2) * norm3 cert16.R_tri * DF3 * D_uni
       < (cert16.N : ℤ) * DF3 * D_uni * D_tri)) = true := by
  decide +kernel

lemma cert16_ok : checkBVIntCert cert16 = true :=
  checkBVIntCert_of_parts cert16 cert16_meta cert16_c1 cert16_c2 cert16_c3m cert16_c3s cert16_c4 cert16_c5

/-- **Tammes `N = 16` Exact Cosine Upper Bound:**
    Every 16-point configuration on the unit sphere `S²` has a distinct pair with inner product
    strictly greater than `3 / 5 = 0.6`. -/
theorem tammes16_upper_bound_cos (pts : Fin 16 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 16, i ≠ j ∧ (3 : ℝ) / 5 < dot3 (pts i) (pts j) := by
  have h := bv_int_cert_sound cert16 cert16_ok pts hs
  simpa [cert16] using h

/-- **Tammes `N = 16` Angular Upper Bound (`< 53.131°`):**
    Every 16-point configuration on `S²` has a distinct pair at spherical distance strictly
    less than `53.131°` (`arccos(3/5) ≈ 53.13010° < 53.131°`), strictly beating Hashimoto (Dec 2026,
    `53.22244°`) and prior Lean 4 records (`54.35228°`). -/
theorem tammes16_upper_bound_deg (pts : Fin 16 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 16, i ≠ j ∧ Real.arccos (dot3 (pts i) (pts j)) < (53131 / 1000 : ℝ) * (Real.pi / 180) := by
  obtain ⟨i, j, hij, hdot⟩ := tammes16_upper_bound_cos pts hs
  refine ⟨i, j, hij, ?_⟩
  set θ : ℝ := (53131 / 1000 : ℝ) * (Real.pi / 180)
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθpi : θ ≤ Real.pi := by dsimp [θ]; linarith
  have hθ_lo : (9273106 / 10000000 : ℝ) < θ := by dsimp [θ]; linarith
  have hcos_le : Real.cos θ ≤ 3 / 5 := by
    have hmono : Real.cos θ ≤ Real.cos (9273106 / 10000000 : ℝ) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith⟩ ⟨hθ0, hθpi⟩ (le_of_lt hθ_lo)
    have htay := cos_le_taylor8 (by norm_num : (0 : ℝ) ≤ 9273106 / 10000000) (by norm_num)
    have hnum : (1 - (9273106 / 10000000 : ℝ) ^ 2 / 2 + (9273106 / 10000000 : ℝ) ^ 4 / 24
        - (9273106 / 10000000 : ℝ) ^ 6 / 720 + (9273106 / 10000000 : ℝ) ^ 8 / 40320) ≤ 3 / 5 := by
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
