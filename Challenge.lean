/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Challenge Statements: Machine-Checked Upper Bounds on the Tammes Problem (`N = 18` and `N = 16`)

Standalone problem statements for unconditional, zero-hypothesis machine-checked upper bounds
on the Tammes spherical packing problem on `S² ⊂ ℝ³`: flagship `N = 18` (`< 49.985° < 50°`)
and companion `N = 16` (`< 53.131°`).
-/

@[expose] public section

namespace TammesBV

abbrev Vec3 := ℝ × ℝ × ℝ

def dot3 (a b : Vec3) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def OnUnitSphere (x : Vec3) : Prop := dot3 x x = 1

/-- **Flagship Tammes `N = 18` Exact Cosine Upper Bound:**
    Every 18-point configuration on the unit sphere `S²` has a distinct pair with inner product
    strictly greater than `643 / 1000 = 0.643`. -/
theorem tammes18_upper_bound_cos (pts : Fin 18 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 18, i ≠ j ∧ (643 : ℝ) / 1000 < dot3 (pts i) (pts j) := by
  sorry

/-- **Flagship Tammes `N = 18` Angular Upper Bound (`< 49.985° < 50°`):**
    Every 18-point configuration on `S²` has a distinct pair at spherical distance strictly
    less than `49.985°` (`arccos(643/1000) ≈ 49.98411° < 49.985° < 50°`). -/
theorem tammes18_upper_bound_deg (pts : Fin 18 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 18, i ≠ j ∧ Real.arccos (dot3 (pts i) (pts j)) < (49985 / 1000 : ℝ) * (Real.pi / 180) := by
  sorry

/-- **Companion Tammes `N = 16` Exact Cosine Upper Bound:**
    Every 16-point configuration on the unit sphere `S²` has a distinct pair with inner product
    strictly greater than `3 / 5 = 0.6`. -/
theorem tammes16_upper_bound_cos (pts : Fin 16 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 16, i ≠ j ∧ (3 : ℝ) / 5 < dot3 (pts i) (pts j) := by
  sorry

/-- **Companion Tammes `N = 16` Angular Upper Bound (`< 53.131°`):**
    Every 16-point configuration on `S²` has a distinct pair at spherical distance strictly
    less than `53.131°` (`arccos(3/5) ≈ 53.13010° < 53.131°`). -/
theorem tammes16_upper_bound_deg (pts : Fin 16 → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin 16, i ≠ j ∧ Real.arccos (dot3 (pts i) (pts j)) < (53131 / 1000 : ℝ) * (Real.pi / 180) := by
  sorry

end TammesBV

end
