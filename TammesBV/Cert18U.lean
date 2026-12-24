/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Cert18Data

@[expose] public section

namespace TammesBV

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private lemma cert18_c1_meta : checkPhi3UvtMeta cert18.d cert18.F_int cert18.Phi3_e = true := by
  decide +kernel

private lemma cert18_uv_m8_m8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-8) = true := by
  decide +kernel
private lemma cert18_uv_m8_m7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-7) = true := by
  decide +kernel
private lemma cert18_uv_m8_m6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-6) = true := by
  decide +kernel
private lemma cert18_uv_m8_m5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-5) = true := by
  decide +kernel
private lemma cert18_uv_m8_m4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-4) = true := by
  decide +kernel
private lemma cert18_uv_m8_m3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-3) = true := by
  decide +kernel
private lemma cert18_uv_m8_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m8_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m8_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (0) = true := by
  decide +kernel
private lemma cert18_uv_m8_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (1) = true := by
  decide +kernel
private lemma cert18_uv_m8_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (2) = true := by
  decide +kernel
private lemma cert18_uv_m8_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (3) = true := by
  decide +kernel
private lemma cert18_uv_m8_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (4) = true := by
  decide +kernel
private lemma cert18_uv_m8_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (5) = true := by
  decide +kernel
private lemma cert18_uv_m8_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (6) = true := by
  decide +kernel
private lemma cert18_uv_m8_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (7) = true := by
  decide +kernel
private lemma cert18_uv_m8_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-8) (8) = true := by
  decide +kernel

private lemma cert18_u_m8 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-8) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-8) ∨ v = (-7) ∨ v = (-6) ∨ v = (-5) ∨ v = (-4) ∨ v = (-3) ∨ v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m8_m8
  · exact cert18_uv_m8_m7
  · exact cert18_uv_m8_m6
  · exact cert18_uv_m8_m5
  · exact cert18_uv_m8_m4
  · exact cert18_uv_m8_m3
  · exact cert18_uv_m8_m2
  · exact cert18_uv_m8_m1
  · exact cert18_uv_m8_0
  · exact cert18_uv_m8_p1
  · exact cert18_uv_m8_p2
  · exact cert18_uv_m8_p3
  · exact cert18_uv_m8_p4
  · exact cert18_uv_m8_p5
  · exact cert18_uv_m8_p6
  · exact cert18_uv_m8_p7
  · exact cert18_uv_m8_p8

private lemma cert18_uv_m7_m7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-7) = true := by
  decide +kernel
private lemma cert18_uv_m7_m6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-6) = true := by
  decide +kernel
private lemma cert18_uv_m7_m5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-5) = true := by
  decide +kernel
private lemma cert18_uv_m7_m4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-4) = true := by
  decide +kernel
private lemma cert18_uv_m7_m3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-3) = true := by
  decide +kernel
private lemma cert18_uv_m7_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m7_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m7_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (0) = true := by
  decide +kernel
private lemma cert18_uv_m7_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (1) = true := by
  decide +kernel
private lemma cert18_uv_m7_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (2) = true := by
  decide +kernel
private lemma cert18_uv_m7_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (3) = true := by
  decide +kernel
private lemma cert18_uv_m7_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (4) = true := by
  decide +kernel
private lemma cert18_uv_m7_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (5) = true := by
  decide +kernel
private lemma cert18_uv_m7_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (6) = true := by
  decide +kernel
private lemma cert18_uv_m7_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (7) = true := by
  decide +kernel
private lemma cert18_uv_m7_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-7) (8) = true := by
  decide +kernel

private lemma cert18_u_m7 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-7) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-7) ∨ v = (-6) ∨ v = (-5) ∨ v = (-4) ∨ v = (-3) ∨ v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m7_m7
  · exact cert18_uv_m7_m6
  · exact cert18_uv_m7_m5
  · exact cert18_uv_m7_m4
  · exact cert18_uv_m7_m3
  · exact cert18_uv_m7_m2
  · exact cert18_uv_m7_m1
  · exact cert18_uv_m7_0
  · exact cert18_uv_m7_p1
  · exact cert18_uv_m7_p2
  · exact cert18_uv_m7_p3
  · exact cert18_uv_m7_p4
  · exact cert18_uv_m7_p5
  · exact cert18_uv_m7_p6
  · exact cert18_uv_m7_p7
  · exact cert18_uv_m7_p8

private lemma cert18_uv_m6_m6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (-6) = true := by
  decide +kernel
private lemma cert18_uv_m6_m5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (-5) = true := by
  decide +kernel
private lemma cert18_uv_m6_m4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (-4) = true := by
  decide +kernel
private lemma cert18_uv_m6_m3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (-3) = true := by
  decide +kernel
private lemma cert18_uv_m6_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m6_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m6_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (0) = true := by
  decide +kernel
private lemma cert18_uv_m6_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (1) = true := by
  decide +kernel
private lemma cert18_uv_m6_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (2) = true := by
  decide +kernel
private lemma cert18_uv_m6_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (3) = true := by
  decide +kernel
private lemma cert18_uv_m6_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (4) = true := by
  decide +kernel
private lemma cert18_uv_m6_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (5) = true := by
  decide +kernel
private lemma cert18_uv_m6_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (6) = true := by
  decide +kernel
private lemma cert18_uv_m6_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (7) = true := by
  decide +kernel
private lemma cert18_uv_m6_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-6) (8) = true := by
  decide +kernel

private lemma cert18_u_m6 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-6) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-6) ∨ v = (-5) ∨ v = (-4) ∨ v = (-3) ∨ v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m6_m6
  · exact cert18_uv_m6_m5
  · exact cert18_uv_m6_m4
  · exact cert18_uv_m6_m3
  · exact cert18_uv_m6_m2
  · exact cert18_uv_m6_m1
  · exact cert18_uv_m6_0
  · exact cert18_uv_m6_p1
  · exact cert18_uv_m6_p2
  · exact cert18_uv_m6_p3
  · exact cert18_uv_m6_p4
  · exact cert18_uv_m6_p5
  · exact cert18_uv_m6_p6
  · exact cert18_uv_m6_p7
  · exact cert18_uv_m6_p8

private lemma cert18_uv_m5_m5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (-5) = true := by
  decide +kernel
private lemma cert18_uv_m5_m4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (-4) = true := by
  decide +kernel
private lemma cert18_uv_m5_m3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (-3) = true := by
  decide +kernel
private lemma cert18_uv_m5_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m5_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m5_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (0) = true := by
  decide +kernel
private lemma cert18_uv_m5_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (1) = true := by
  decide +kernel
private lemma cert18_uv_m5_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (2) = true := by
  decide +kernel
private lemma cert18_uv_m5_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (3) = true := by
  decide +kernel
private lemma cert18_uv_m5_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (4) = true := by
  decide +kernel
private lemma cert18_uv_m5_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (5) = true := by
  decide +kernel
private lemma cert18_uv_m5_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (6) = true := by
  decide +kernel
private lemma cert18_uv_m5_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (7) = true := by
  decide +kernel
private lemma cert18_uv_m5_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-5) (8) = true := by
  decide +kernel

private lemma cert18_u_m5 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-5) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-5) ∨ v = (-4) ∨ v = (-3) ∨ v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m5_m5
  · exact cert18_uv_m5_m4
  · exact cert18_uv_m5_m3
  · exact cert18_uv_m5_m2
  · exact cert18_uv_m5_m1
  · exact cert18_uv_m5_0
  · exact cert18_uv_m5_p1
  · exact cert18_uv_m5_p2
  · exact cert18_uv_m5_p3
  · exact cert18_uv_m5_p4
  · exact cert18_uv_m5_p5
  · exact cert18_uv_m5_p6
  · exact cert18_uv_m5_p7
  · exact cert18_uv_m5_p8

private lemma cert18_uv_m4_m4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (-4) = true := by
  decide +kernel
private lemma cert18_uv_m4_m3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (-3) = true := by
  decide +kernel
private lemma cert18_uv_m4_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m4_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m4_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (0) = true := by
  decide +kernel
private lemma cert18_uv_m4_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (1) = true := by
  decide +kernel
private lemma cert18_uv_m4_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (2) = true := by
  decide +kernel
private lemma cert18_uv_m4_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (3) = true := by
  decide +kernel
private lemma cert18_uv_m4_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (4) = true := by
  decide +kernel
private lemma cert18_uv_m4_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (5) = true := by
  decide +kernel
private lemma cert18_uv_m4_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (6) = true := by
  decide +kernel
private lemma cert18_uv_m4_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (7) = true := by
  decide +kernel
private lemma cert18_uv_m4_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-4) (8) = true := by
  decide +kernel

private lemma cert18_u_m4 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-4) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-4) ∨ v = (-3) ∨ v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m4_m4
  · exact cert18_uv_m4_m3
  · exact cert18_uv_m4_m2
  · exact cert18_uv_m4_m1
  · exact cert18_uv_m4_0
  · exact cert18_uv_m4_p1
  · exact cert18_uv_m4_p2
  · exact cert18_uv_m4_p3
  · exact cert18_uv_m4_p4
  · exact cert18_uv_m4_p5
  · exact cert18_uv_m4_p6
  · exact cert18_uv_m4_p7
  · exact cert18_uv_m4_p8

private lemma cert18_uv_m3_m3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (-3) = true := by
  decide +kernel
private lemma cert18_uv_m3_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m3_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m3_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (0) = true := by
  decide +kernel
private lemma cert18_uv_m3_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (1) = true := by
  decide +kernel
private lemma cert18_uv_m3_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (2) = true := by
  decide +kernel
private lemma cert18_uv_m3_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (3) = true := by
  decide +kernel
private lemma cert18_uv_m3_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (4) = true := by
  decide +kernel
private lemma cert18_uv_m3_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (5) = true := by
  decide +kernel
private lemma cert18_uv_m3_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (6) = true := by
  decide +kernel
private lemma cert18_uv_m3_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (7) = true := by
  decide +kernel
private lemma cert18_uv_m3_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-3) (8) = true := by
  decide +kernel

private lemma cert18_u_m3 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-3) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-3) ∨ v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m3_m3
  · exact cert18_uv_m3_m2
  · exact cert18_uv_m3_m1
  · exact cert18_uv_m3_0
  · exact cert18_uv_m3_p1
  · exact cert18_uv_m3_p2
  · exact cert18_uv_m3_p3
  · exact cert18_uv_m3_p4
  · exact cert18_uv_m3_p5
  · exact cert18_uv_m3_p6
  · exact cert18_uv_m3_p7
  · exact cert18_uv_m3_p8

private lemma cert18_uv_m2_m2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (-2) = true := by
  decide +kernel
private lemma cert18_uv_m2_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m2_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (0) = true := by
  decide +kernel
private lemma cert18_uv_m2_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (1) = true := by
  decide +kernel
private lemma cert18_uv_m2_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (2) = true := by
  decide +kernel
private lemma cert18_uv_m2_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (3) = true := by
  decide +kernel
private lemma cert18_uv_m2_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (4) = true := by
  decide +kernel
private lemma cert18_uv_m2_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (5) = true := by
  decide +kernel
private lemma cert18_uv_m2_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (6) = true := by
  decide +kernel
private lemma cert18_uv_m2_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (7) = true := by
  decide +kernel
private lemma cert18_uv_m2_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-2) (8) = true := by
  decide +kernel

private lemma cert18_u_m2 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-2) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-2) ∨ v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m2_m2
  · exact cert18_uv_m2_m1
  · exact cert18_uv_m2_0
  · exact cert18_uv_m2_p1
  · exact cert18_uv_m2_p2
  · exact cert18_uv_m2_p3
  · exact cert18_uv_m2_p4
  · exact cert18_uv_m2_p5
  · exact cert18_uv_m2_p6
  · exact cert18_uv_m2_p7
  · exact cert18_uv_m2_p8

private lemma cert18_uv_m1_m1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (-1) = true := by
  decide +kernel
private lemma cert18_uv_m1_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (0) = true := by
  decide +kernel
private lemma cert18_uv_m1_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (1) = true := by
  decide +kernel
private lemma cert18_uv_m1_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (2) = true := by
  decide +kernel
private lemma cert18_uv_m1_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (3) = true := by
  decide +kernel
private lemma cert18_uv_m1_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (4) = true := by
  decide +kernel
private lemma cert18_uv_m1_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (5) = true := by
  decide +kernel
private lemma cert18_uv_m1_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (6) = true := by
  decide +kernel
private lemma cert18_uv_m1_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (7) = true := by
  decide +kernel
private lemma cert18_uv_m1_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (-1) (8) = true := by
  decide +kernel

private lemma cert18_u_m1 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (-1) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (-1) ∨ v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_m1_m1
  · exact cert18_uv_m1_0
  · exact cert18_uv_m1_p1
  · exact cert18_uv_m1_p2
  · exact cert18_uv_m1_p3
  · exact cert18_uv_m1_p4
  · exact cert18_uv_m1_p5
  · exact cert18_uv_m1_p6
  · exact cert18_uv_m1_p7
  · exact cert18_uv_m1_p8

private lemma cert18_uv_0_0 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (0) = true := by
  decide +kernel
private lemma cert18_uv_0_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (1) = true := by
  decide +kernel
private lemma cert18_uv_0_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (2) = true := by
  decide +kernel
private lemma cert18_uv_0_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (3) = true := by
  decide +kernel
private lemma cert18_uv_0_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (4) = true := by
  decide +kernel
private lemma cert18_uv_0_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (5) = true := by
  decide +kernel
private lemma cert18_uv_0_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (6) = true := by
  decide +kernel
private lemma cert18_uv_0_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (7) = true := by
  decide +kernel
private lemma cert18_uv_0_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (0) (8) = true := by
  decide +kernel

private lemma cert18_u_0 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (0) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (0) ∨ v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_0_0
  · exact cert18_uv_0_p1
  · exact cert18_uv_0_p2
  · exact cert18_uv_0_p3
  · exact cert18_uv_0_p4
  · exact cert18_uv_0_p5
  · exact cert18_uv_0_p6
  · exact cert18_uv_0_p7
  · exact cert18_uv_0_p8

private lemma cert18_uv_p1_p1 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (1) = true := by
  decide +kernel
private lemma cert18_uv_p1_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (2) = true := by
  decide +kernel
private lemma cert18_uv_p1_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (3) = true := by
  decide +kernel
private lemma cert18_uv_p1_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (4) = true := by
  decide +kernel
private lemma cert18_uv_p1_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (5) = true := by
  decide +kernel
private lemma cert18_uv_p1_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (6) = true := by
  decide +kernel
private lemma cert18_uv_p1_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (7) = true := by
  decide +kernel
private lemma cert18_uv_p1_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (1) (8) = true := by
  decide +kernel

private lemma cert18_u_p1 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (1) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (1) ∨ v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_p1_p1
  · exact cert18_uv_p1_p2
  · exact cert18_uv_p1_p3
  · exact cert18_uv_p1_p4
  · exact cert18_uv_p1_p5
  · exact cert18_uv_p1_p6
  · exact cert18_uv_p1_p7
  · exact cert18_uv_p1_p8

private lemma cert18_uv_p2_p2 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (2) = true := by
  decide +kernel
private lemma cert18_uv_p2_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (3) = true := by
  decide +kernel
private lemma cert18_uv_p2_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (4) = true := by
  decide +kernel
private lemma cert18_uv_p2_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (5) = true := by
  decide +kernel
private lemma cert18_uv_p2_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (6) = true := by
  decide +kernel
private lemma cert18_uv_p2_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (7) = true := by
  decide +kernel
private lemma cert18_uv_p2_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (2) (8) = true := by
  decide +kernel

private lemma cert18_u_p2 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (2) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (2) ∨ v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_p2_p2
  · exact cert18_uv_p2_p3
  · exact cert18_uv_p2_p4
  · exact cert18_uv_p2_p5
  · exact cert18_uv_p2_p6
  · exact cert18_uv_p2_p7
  · exact cert18_uv_p2_p8

private lemma cert18_uv_p3_p3 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (3) (3) = true := by
  decide +kernel
private lemma cert18_uv_p3_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (3) (4) = true := by
  decide +kernel
private lemma cert18_uv_p3_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (3) (5) = true := by
  decide +kernel
private lemma cert18_uv_p3_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (3) (6) = true := by
  decide +kernel
private lemma cert18_uv_p3_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (3) (7) = true := by
  decide +kernel
private lemma cert18_uv_p3_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (3) (8) = true := by
  decide +kernel

private lemma cert18_u_p3 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (3) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (3) ∨ v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_p3_p3
  · exact cert18_uv_p3_p4
  · exact cert18_uv_p3_p5
  · exact cert18_uv_p3_p6
  · exact cert18_uv_p3_p7
  · exact cert18_uv_p3_p8

private lemma cert18_uv_p4_p4 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (4) (4) = true := by
  decide +kernel
private lemma cert18_uv_p4_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (4) (5) = true := by
  decide +kernel
private lemma cert18_uv_p4_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (4) (6) = true := by
  decide +kernel
private lemma cert18_uv_p4_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (4) (7) = true := by
  decide +kernel
private lemma cert18_uv_p4_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (4) (8) = true := by
  decide +kernel

private lemma cert18_u_p4 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (4) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (4) ∨ v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact cert18_uv_p4_p4
  · exact cert18_uv_p4_p5
  · exact cert18_uv_p4_p6
  · exact cert18_uv_p4_p7
  · exact cert18_uv_p4_p8

private lemma cert18_uv_p5_p5 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (5) (5) = true := by
  decide +kernel
private lemma cert18_uv_p5_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (5) (6) = true := by
  decide +kernel
private lemma cert18_uv_p5_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (5) (7) = true := by
  decide +kernel
private lemma cert18_uv_p5_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (5) (8) = true := by
  decide +kernel

private lemma cert18_u_p5 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (5) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (5) ∨ v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl
  · exact cert18_uv_p5_p5
  · exact cert18_uv_p5_p6
  · exact cert18_uv_p5_p7
  · exact cert18_uv_p5_p8

private lemma cert18_uv_p6_p6 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (6) (6) = true := by
  decide +kernel
private lemma cert18_uv_p6_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (6) (7) = true := by
  decide +kernel
private lemma cert18_uv_p6_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (6) (8) = true := by
  decide +kernel

private lemma cert18_u_p6 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (6) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (6) ∨ v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl
  · exact cert18_uv_p6_p6
  · exact cert18_uv_p6_p7
  · exact cert18_uv_p6_p8

private lemma cert18_uv_p7_p7 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (7) (7) = true := by
  decide +kernel
private lemma cert18_uv_p7_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (7) (8) = true := by
  decide +kernel

private lemma cert18_u_p7 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (7) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (7) ∨ v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl
  · exact cert18_uv_p7_p7
  · exact cert18_uv_p7_p8

private lemma cert18_uv_p8_p8 : checkPhi3UvtRow cert18.d cert18.F_int cert18.Phi3_e (8) (8) = true := by
  decide +kernel

private lemma cert18_u_p8 : checkPhi3UvtSlice cert18.d cert18.F_int cert18.Phi3_e (8) = true := by
  refine checkPhi3UvtSlice_of_rows fun v hv huv => ?_
  have hmem : v = (8) := by
    have hgrid : v ∈ symGrid 16 := by simpa [cert18] using hv
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl
  · exact cert18_uv_p8_p8

lemma cert18_c1 : checkPhi3Uvt cert18.d cert18.F_int cert18.Phi3_e = true := by
  refine checkPhi3Uvt_of_parts cert18_c1_meta fun u hu => ?_
  have hmem : u = (-8) ∨ u = (-7) ∨ u = (-6) ∨ u = (-5) ∨ u = (-4) ∨ u = (-3) ∨ u = (-2) ∨ u = (-1) ∨ u = (0) ∨ u = (1) ∨ u = (2) ∨ u = (3) ∨ u = (4) ∨ u = (5) ∨ u = (6) ∨ u = (7) ∨ u = (8) := by
    have hgrid : u ∈ symGrid 16 := by simpa [cert18] using hu
    simp only [symGrid, List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hgrid
    rcases hgrid with ⟨i, hi, rfl⟩; omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert18_u_m8
  · exact cert18_u_m7
  · exact cert18_u_m6
  · exact cert18_u_m5
  · exact cert18_u_m4
  · exact cert18_u_m3
  · exact cert18_u_m2
  · exact cert18_u_m1
  · exact cert18_u_0
  · exact cert18_u_p1
  · exact cert18_u_p2
  · exact cert18_u_p3
  · exact cert18_u_p4
  · exact cert18_u_p5
  · exact cert18_u_p6
  · exact cert18_u_p7
  · exact cert18_u_p8

end TammesBV

end
