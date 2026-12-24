/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Cert16
public import TammesBV.Cert18

/-!
# Solution: Pure Lean 4.36.0 Machine-Checked Upper Bounds for the Tammes Problem (`N = 18` and `N = 16`)

Exposes the four target theorems matching `Challenge.lean`:
- `TammesBV.tammes18_upper_bound_cos` (`N = 18`, `cos θ > 643 / 1000`)
- `TammesBV.tammes18_upper_bound_deg` (`N = 18`, `θ < 49.985° < 50°`)
- `TammesBV.tammes16_upper_bound_cos` (`N = 16`, `cos θ > 3 / 5`)
- `TammesBV.tammes16_upper_bound_deg` (`N = 16`, `θ < 53.131°`)

Zero `sorry`, zero `native_decide`, zero `Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
Does not import `Challenge.lean`.
-/
