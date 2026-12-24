/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Core
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# TammesBV.PolyCert — Pure Lean `v4.36.0` Kronecker-Packed Polynomial & SOS Verifier

Zero `sorry`, zero `native_decide`, zero `Float`.
Verifies exact integer polynomial identities and weighted sum-of-squares decompositions on
the univariate interval `[-1, c]` and on the symmetric 3-point domain `Δ_c` using:
1. Dense integer polynomials `P1`, `P2`, `P3` in 1, 2, 3 variables,
2. Kronecker base-`B` packing (`evZ1`, `evZ2`) + multi-slice evaluation (`evZ3`),
3. Exact universal box mapping `(e₁, e₂, e₃) ↦ (X, Y, Z) ∈ [-1, 1]³` on `Δ_c`,
4. `ℓ¹` residual absorption directly into `bv_three_point_bound_slack`,
5. Pure-algebra Taylor enclosure of `Real.cos` for exact degree-angle upper bounds.
-/

@[expose] public section

namespace TammesBV

open scoped BigOperators
open Polynomial

/-! ## Section 1: Dense integer polynomials in 1, 2, and 3 variables -/

abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2

noncomputable def ev1 : P1 → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * ev1 p x

noncomputable def ev2 : P2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, x, y => ev1 a x + y * ev2 p x y

noncomputable def ev3 : P3 → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | q :: ps, x, y, z => ev2 q x y + z * ev3 ps x y z

def evZ1 (B : ℤ) : P1 → ℤ
  | [] => 0
  | a :: p => a + B * evZ1 B p

def evZ2 (Bx By : ℤ) : P2 → ℤ
  | [] => 0
  | a :: p => evZ1 Bx a + By * evZ2 Bx By p

def evZ3 (Bx By Bz : ℤ) : P3 → ℤ
  | [] => 0
  | q :: ps => evZ2 Bx By q + Bz * evZ3 Bx By Bz ps

def norm1 : P1 → ℤ
  | [] => 0
  | a :: p => |a| + norm1 p

def norm2 : P2 → ℤ
  | [] => 0
  | a :: p => norm1 a + norm2 p

def norm3 : P3 → ℤ
  | [] => 0
  | q :: ps => norm2 q + norm3 ps

def norm3At (M : ℤ) : P3 → ℤ
  | [] => 0
  | q :: ps => norm2 q + M * norm3At M ps

def norm2At (My : ℤ) : P2 → ℤ
  | [] => 0
  | a :: p => norm1 a + My * norm2At My p

def norm3At2 (My Mz : ℤ) : P3 → ℤ
  | [] => 0
  | q :: ps => norm2At My q + Mz * norm3At2 My Mz ps

def mlen2 : P2 → ℕ
  | [] => 0
  | a :: p => max a.length (mlen2 p)

def mlen3 : P3 → ℕ
  | [] => 0
  | q :: ps => max (mlen2 q) (mlen3 ps)

def mlenY3 : P3 → ℕ
  | [] => 0
  | q :: ps => max q.length (mlenY3 ps)

/-! ### Arithmetic operations on `P1`, `P2`, `P3` -/

def add1 : P1 → P1 → P1
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q

def smul1 (k : ℤ) : P1 → P1
  | [] => []
  | a :: p => (k * a) :: smul1 k p

def mul1 : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)

def add2 : P2 → P2 → P2
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q

def smul2 (k : ℤ) : P2 → P2
  | [] => []
  | a :: p => smul1 k a :: smul2 k p

def rmul2 (r : P1) : P2 → P2
  | [] => []
  | a :: p => mul1 r a :: rmul2 r p

def mul2 : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add2 (rmul2 a q) ([] :: mul2 p q)

def add3 : P3 → P3 → P3
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add2 a b :: add3 p q

def smul3 (k : ℤ) : P3 → P3
  | [] => []
  | a :: p => smul2 k a :: smul3 k p

def rmul3 (r : P2) : P3 → P3
  | [] => []
  | a :: p => mul2 r a :: rmul3 r p

def mul3 : P3 → P3 → P3
  | [], _ => []
  | a :: p, q => add3 (rmul3 a q) ([] :: mul3 p q)

/-! ### Evaluation, norm, and length lemmas -/

lemma cast_evZ1 (B : ℤ) (p : P1) : ((evZ1 B p : ℤ) : ℝ) = ev1 p (B : ℝ) := by
  induction p with
  | nil => simp [evZ1, ev1]
  | cons a p ih => simp only [evZ1, ev1, Int.cast_add, Int.cast_mul, ih]

lemma cast_evZ2 (Bx By : ℤ) (p : P2) : ((evZ2 Bx By p : ℤ) : ℝ) = ev2 p (Bx : ℝ) (By : ℝ) := by
  induction p with
  | nil => simp [evZ2, ev2]
  | cons a p ih => simp only [evZ2, ev2, Int.cast_add, Int.cast_mul, cast_evZ1, ih]

lemma cast_evZ3 (Bx By Bz : ℤ) (p : P3) :
    ((evZ3 Bx By Bz p : ℤ) : ℝ) = ev3 p (Bx : ℝ) (By : ℝ) (Bz : ℝ) := by
  induction p with
  | nil => simp [evZ3, ev3]
  | cons q ps ih => simp only [evZ3, ev3, Int.cast_add, Int.cast_mul, cast_evZ2, ih]

lemma ev1_add (p q : P1) (x : ℝ) : ev1 (add1 p q) x = ev1 p x + ev1 q x := by
  induction p generalizing q with
  | nil => simp [add1, ev1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1, ev1]
    | cons b q => simp only [add1, ev1, ih, Int.cast_add]; ring

lemma ev1_smul (k : ℤ) (p : P1) (x : ℝ) : ev1 (smul1 k p) x = (k : ℝ) * ev1 p x := by
  induction p with
  | nil => simp [smul1, ev1]
  | cons a p ih => simp only [smul1, ev1, ih, Int.cast_mul]; ring

lemma ev1_mul (p q : P1) (x : ℝ) : ev1 (mul1 p q) x = ev1 p x * ev1 q x := by
  induction p with
  | nil => simp [mul1, ev1]
  | cons a p ih => simp only [mul1, ev1_add, ev1_smul, ev1, ih, Int.cast_zero, zero_add]; ring

lemma ev2_add (p q : P2) (x y : ℝ) : ev2 (add2 p q) x y = ev2 p x y + ev2 q x y := by
  induction p generalizing q with
  | nil => simp [add2, ev2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2, ev2]
    | cons b q => simp only [add2, ev2, ev1_add, ih]; ring

lemma ev2_smul (k : ℤ) (p : P2) (x y : ℝ) : ev2 (smul2 k p) x y = (k : ℝ) * ev2 p x y := by
  induction p with
  | nil => simp [smul2, ev2]
  | cons a p ih => simp only [smul2, ev2, ev1_smul, ih]; ring

lemma ev2_rmul (r : P1) (p : P2) (x y : ℝ) : ev2 (rmul2 r p) x y = ev1 r x * ev2 p x y := by
  induction p with
  | nil => simp [rmul2, ev2]
  | cons a p ih => simp only [rmul2, ev2, ev1_mul, ih]; ring

lemma ev2_mul (p q : P2) (x y : ℝ) : ev2 (mul2 p q) x y = ev2 p x y * ev2 q x y := by
  induction p with
  | nil => simp [mul2, ev2]
  | cons a p ih => simp only [mul2, ev2_add, ev2_rmul, ev2, ev1, zero_add, ih]; ring

lemma ev3_add (p q : P3) (x y z : ℝ) : ev3 (add3 p q) x y z = ev3 p x y z + ev3 q x y z := by
  induction p generalizing q with
  | nil => simp [add3, ev3]
  | cons a p ih =>
    cases q with
    | nil => simp [add3, ev3]
    | cons b q => simp only [add3, ev3, ev2_add, ih]; ring

lemma ev3_smul (k : ℤ) (p : P3) (x y z : ℝ) : ev3 (smul3 k p) x y z = (k : ℝ) * ev3 p x y z := by
  induction p with
  | nil => simp [smul3, ev3]
  | cons a p ih => simp only [smul3, ev3, ev2_smul, ih]; ring

lemma ev3_rmul (r : P2) (p : P3) (x y z : ℝ) : ev3 (rmul3 r p) x y z = ev2 r x y * ev3 p x y z := by
  induction p with
  | nil => simp [rmul3, ev3]
  | cons a p ih => simp only [rmul3, ev3, ev2_mul, ih]; ring

lemma ev3_mul (p q : P3) (x y z : ℝ) : ev3 (mul3 p q) x y z = ev3 p x y z * ev3 q x y z := by
  induction p with
  | nil => simp [mul3, ev3]
  | cons a p ih => simp only [mul3, ev3_add, ev3_rmul, ev3, ev2, zero_add, ih]; ring

lemma norm1_nonneg (p : P1) : 0 ≤ norm1 p := by
  induction p with
  | nil => simp [norm1]
  | cons a p ih => simp only [norm1]; linarith [abs_nonneg a]

lemma norm2_nonneg (p : P2) : 0 ≤ norm2 p := by
  induction p with
  | nil => simp [norm2]
  | cons a p ih => simp only [norm2]; linarith [norm1_nonneg a]

lemma norm3_nonneg (p : P3) : 0 ≤ norm3 p := by
  induction p with
  | nil => simp [norm3]
  | cons q ps ih => simp only [norm3]; linarith [norm2_nonneg q]

lemma norm3At_nonneg {M : ℤ} (hM : 0 ≤ M) (p : P3) : 0 ≤ norm3At M p := by
  induction p with
  | nil => simp [norm3At]
  | cons q ps ih => simp only [norm3At]; nlinarith [norm2_nonneg q]

lemma norm2At_nonneg {My : ℤ} (hMy : 0 ≤ My) (p : P2) : 0 ≤ norm2At My p := by
  induction p with
  | nil => simp [norm2At]
  | cons a p ih => simp only [norm2At]; nlinarith [norm1_nonneg a]

lemma norm3At2_nonneg {My Mz : ℤ} (hMy : 0 ≤ My) (hMz : 0 ≤ Mz) (p : P3) :
    0 ≤ norm3At2 My Mz p := by
  induction p with
  | nil => simp [norm3At2]
  | cons q ps ih => simp only [norm3At2]; nlinarith [norm2At_nonneg hMy q]

lemma abs_ev1_le (p : P1) {x : ℝ} (hx : |x| ≤ 1) : |ev1 p x| ≤ (norm1 p : ℝ) := by
  induction p with
  | nil => simp [ev1, norm1]
  | cons a p ih =>
    simp only [ev1, norm1, Int.cast_add, Int.cast_abs]
    calc |(a : ℝ) + x * ev1 p x| ≤ |(a : ℝ)| + |x * ev1 p x| := abs_add_le _ _
      _ = |(a : ℝ)| + |x| * |ev1 p x| := by rw [abs_mul]
      _ ≤ |(a : ℝ)| + 1 * (norm1 p : ℝ) := by
          have : |x| * |ev1 p x| ≤ 1 * (norm1 p : ℝ) :=
            mul_le_mul hx ih (abs_nonneg _) zero_le_one
          linarith
      _ = |(a : ℝ)| + (norm1 p : ℝ) := by ring

lemma abs_ev2_le (p : P2) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |ev2 p x y| ≤ (norm2 p : ℝ) := by
  induction p with
  | nil => simp [ev2, norm2]
  | cons a p ih =>
    simp only [ev2, norm2, Int.cast_add]
    calc |ev1 a x + y * ev2 p x y| ≤ |ev1 a x| + |y * ev2 p x y| := abs_add_le _ _
      _ = |ev1 a x| + |y| * |ev2 p x y| := by rw [abs_mul]
      _ ≤ (norm1 a : ℝ) + 1 * (norm2 p : ℝ) := by
          have h1 := abs_ev1_le a hx
          have h2 : |y| * |ev2 p x y| ≤ 1 * (norm2 p : ℝ) :=
            mul_le_mul hy ih (abs_nonneg _) zero_le_one
          linarith
      _ = (norm1 a : ℝ) + (norm2 p : ℝ) := by ring

lemma abs_ev3_le (p : P3) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |ev3 p x y z| ≤ (norm3 p : ℝ) := by
  induction p with
  | nil => simp [ev3, norm3]
  | cons q ps ih =>
    simp only [ev3, norm3, Int.cast_add]
    calc |ev2 q x y + z * ev3 ps x y z| ≤ |ev2 q x y| + |z * ev3 ps x y z| := abs_add_le _ _
      _ = |ev2 q x y| + |z| * |ev3 ps x y z| := by rw [abs_mul]
      _ ≤ (norm2 q : ℝ) + 1 * (norm3 ps : ℝ) := by
          have h1 := abs_ev2_le q hx hy
          have h2 : |z| * |ev3 ps x y z| ≤ 1 * (norm3 ps : ℝ) :=
            mul_le_mul hz ih (abs_nonneg _) zero_le_one
          linarith
      _ = (norm2 q : ℝ) + (norm3 ps : ℝ) := by ring

lemma norm1_add (p q : P1) : norm1 (add1 p q) ≤ norm1 p + norm1 q := by
  induction p generalizing q with
  | nil => simp [add1, norm1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1, norm1]
    | cons b q => simp only [add1, norm1]; linarith [abs_add_le a b, ih q]

lemma norm1_smul (k : ℤ) (p : P1) : norm1 (smul1 k p) = |k| * norm1 p := by
  induction p with
  | nil => simp [smul1, norm1]
  | cons a p ih => simp only [smul1, norm1, ih, abs_mul]; ring

lemma norm1_mul (p q : P1) : norm1 (mul1 p q) ≤ norm1 p * norm1 q := by
  induction p with
  | nil => simp [mul1, norm1]
  | cons a p ih =>
    have h := norm1_add (smul1 a q) (0 :: mul1 p q)
    simp only [mul1, norm1, abs_zero, zero_add, norm1_smul] at h ⊢
    nlinarith [norm1_nonneg q]

lemma norm2_add (p q : P2) : norm2 (add2 p q) ≤ norm2 p + norm2 q := by
  induction p generalizing q with
  | nil => simp [add2, norm2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2, norm2]
    | cons b q => simp only [add2, norm2]; linarith [norm1_add a b, ih q]

lemma norm2_smul (k : ℤ) (p : P2) : norm2 (smul2 k p) = |k| * norm2 p := by
  induction p with
  | nil => simp [smul2, norm2]
  | cons a p ih => simp only [smul2, norm2, norm1_smul, ih]; ring

lemma norm2_rmul (r : P1) (p : P2) : norm2 (rmul2 r p) ≤ norm1 r * norm2 p := by
  induction p with
  | nil => simp [rmul2, norm2]
  | cons a p ih => simp only [rmul2, norm2]; nlinarith [norm1_mul r a, norm1_nonneg r]

lemma norm2_mul (p q : P2) : norm2 (mul2 p q) ≤ norm2 p * norm2 q := by
  induction p with
  | nil => simp [mul2, norm2]
  | cons a p ih =>
    have h := norm2_add (rmul2 a q) ([] :: mul2 p q)
    simp only [mul2, norm2, norm1, zero_add] at h ⊢
    linarith [norm2_rmul a q]

lemma norm3At_add {M : ℤ} (hM : 0 ≤ M) (p q : P3) :
    norm3At M (add3 p q) ≤ norm3At M p + norm3At M q := by
  induction p generalizing q with
  | nil => simp [add3, norm3At]
  | cons a p ih =>
    cases q with
    | nil => simp [add3, norm3At]
    | cons b q => simp only [add3, norm3At]; nlinarith [norm2_add a b, ih q]

lemma norm3At_smul {M : ℤ} (k : ℤ) (p : P3) :
    norm3At M (smul3 k p) = |k| * norm3At M p := by
  induction p with
  | nil => simp [smul3, norm3At]
  | cons a p ih => simp only [smul3, norm3At, norm2_smul, ih]; ring

lemma norm3At_rmul {M : ℤ} (hM : 0 ≤ M) (r : P2) (p : P3) :
    norm3At M (rmul3 r p) ≤ norm2 r * norm3At M p := by
  induction p with
  | nil => simp [rmul3, norm3At]
  | cons a p ih =>
    simp only [rmul3, norm3At]
    nlinarith [norm2_mul r a, norm2_nonneg r]

lemma norm3At_mul {M : ℤ} (hM : 0 ≤ M) (p q : P3) :
    norm3At M (mul3 p q) ≤ norm3At M p * norm3At M q := by
  induction p with
  | nil => simp [mul3, norm3At]
  | cons a p ih =>
    have h := norm3At_add hM (rmul3 a q) ([] :: mul3 p q)
    simp only [mul3, norm3At, norm2, zero_add] at h ⊢
    nlinarith [norm3At_rmul hM a q, norm3At_nonneg hM q]

lemma length_add1 (p q : P1) : (add1 p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1]
    | cons b q => simp only [add1, List.length_cons, ih]; omega

lemma length_smul1 (k : ℤ) (p : P1) : (smul1 k p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [smul1, ih]

lemma length_mul1 (p q : P1) : (mul1 p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul1]
  | cons a p ih => simp only [mul1, length_add1, length_smul1, List.length_cons]; omega

lemma mlen2_add (p q : P2) : mlen2 (add2 p q) ≤ max (mlen2 p) (mlen2 q) := by
  induction p generalizing q with
  | nil => simp [add2, mlen2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2, mlen2]
    | cons b q => simp only [add2, mlen2, length_add1]; have := ih q; omega

lemma mlen2_smul (k : ℤ) (p : P2) : mlen2 (smul2 k p) = mlen2 p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [smul2, mlen2, ih, length_smul1]

lemma mlen2_rmul (r : P1) (p : P2) : mlen2 (rmul2 r p) ≤ r.length + mlen2 p := by
  induction p with
  | nil => simp [rmul2, mlen2]
  | cons a p ih => simp only [rmul2, mlen2]; have := length_mul1 r a; omega

lemma mlen2_mul (p q : P2) : mlen2 (mul2 p q) ≤ mlen2 p + mlen2 q := by
  induction p with
  | nil => simp [mul2, mlen2]
  | cons a p ih =>
    have h := mlen2_add (rmul2 a q) ([] :: mul2 p q)
    have h2 := mlen2_rmul a q
    simp only [mul2, mlen2, List.length_nil] at h ⊢
    omega

lemma mlen3_add (p q : P3) : mlen3 (add3 p q) ≤ max (mlen3 p) (mlen3 q) := by
  induction p generalizing q with
  | nil => simp [add3, mlen3]
  | cons a p ih =>
    cases q with
    | nil => simp [add3, mlen3]
    | cons b q => simp only [add3, mlen3]; have := mlen2_add a b; have := ih q; omega

lemma mlen3_smul (k : ℤ) (p : P3) : mlen3 (smul3 k p) = mlen3 p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [smul3, mlen3, ih, mlen2_smul]

lemma mlen3_rmul (r : P2) (p : P3) : mlen3 (rmul3 r p) ≤ mlen2 r + mlen3 p := by
  induction p with
  | nil => simp [rmul3, mlen3]
  | cons a p ih => simp only [rmul3, mlen3]; have := mlen2_mul r a; omega

lemma mlen3_mul (p q : P3) : mlen3 (mul3 p q) ≤ mlen3 p + mlen3 q := by
  induction p with
  | nil => simp [mul3, mlen3]
  | cons a p ih =>
    have h := mlen3_add (rmul3 a q) ([] :: mul3 p q)
    have h2 := mlen3_rmul a q
    simp only [mul3, mlen3, mlen2] at h ⊢
    omega

lemma length_add3 (p q : P3) : (add3 p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add3]
  | cons a p ih =>
    cases q with
    | nil => simp [add3]
    | cons b q => simp only [add3, List.length_cons, ih]; omega

lemma length_smul3 (k : ℤ) (p : P3) : (smul3 k p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [smul3, ih]

lemma length_rmul3 (r : P2) (p : P3) : (rmul3 r p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [rmul3, ih]

lemma length_mul3 (p q : P3) : (mul3 p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul3]
  | cons a p ih => simp only [mul3, length_add3, length_rmul3, List.length_cons]; omega

/-! ### Pure-`Nat` Sign-Magnitude Kernel Evaluator (`SN = Bool × ℕ`)

Uses native `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.ble`, `Nat.beq` directly (avoiding `Int`
symbolic reduction overhead in `leanchecker`, `nanoda_bin`, and `con-ron`). -/

abbrev SN := Bool × ℕ

def snToZ (x : SN) : ℤ := if x.1 then -((x.2 : ℕ) : ℤ) else ((x.2 : ℕ) : ℤ)

def snOfInt : ℤ → SN
  | Int.ofNat n => (false, n)
  | Int.negSucc n => (true, Nat.add n 1)

def snAdd (a b : SN) : SN :=
  if a.1 == b.1 then (a.1, Nat.add a.2 b.2)
  else if Nat.ble a.2 b.2 then (b.1, Nat.sub b.2 a.2)
  else (a.1, Nat.sub a.2 b.2)

def snMul (a b : SN) : SN := (a.1 != b.1, Nat.mul a.2 b.2)

def snMulNat (k : ℕ) (a : SN) : SN := (a.1, Nat.mul k a.2)

def snSq (a : SN) : SN := (false, Nat.mul a.2 a.2)

def snEq (a b : SN) : Bool :=
  (Nat.beq a.2 0 && Nat.beq b.2 0) || (a.1 == b.1 && Nat.beq a.2 b.2)

lemma snToZ_snOfInt (z : ℤ) : snToZ (snOfInt z) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => simp [snOfInt, snToZ, Int.negSucc_eq]

lemma snToZ_snAdd (a b : SN) : snToZ (snAdd a b) = snToZ a + snToZ b := by
  rcases a with ⟨sa, ma⟩; rcases b with ⟨sb, mb⟩
  cases sa <;> cases sb
  · simp [snAdd, snToZ]
  · simp only [snAdd, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
    split_ifs with h
    · have hle : ma ≤ mb := Nat.ble_eq.mp h
      simp only [snToZ, ↓reduceIte, Bool.false_eq_true]
      change -((mb - ma : ℕ) : ℤ) = (ma : ℤ) + -(mb : ℤ); omega
    · have hlt : mb < ma := by
        have h' : ¬ (ma ≤ mb) := by rwa [← Nat.ble_eq]
        omega
      simp only [snToZ, Bool.false_eq_true, ↓reduceIte]
      change ((ma - mb : ℕ) : ℤ) = (ma : ℤ) + -(mb : ℤ); omega
  · simp only [snAdd, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
    split_ifs with h
    · have hle : ma ≤ mb := Nat.ble_eq.mp h
      simp only [snToZ, Bool.false_eq_true, ↓reduceIte]
      change ((mb - ma : ℕ) : ℤ) = -(ma : ℤ) + (mb : ℤ); omega
    · have hlt : mb < ma := by
        have h' : ¬ (ma ≤ mb) := by rwa [← Nat.ble_eq]
        omega
      simp only [snToZ, ↓reduceIte, Bool.false_eq_true]
      change -((ma - mb : ℕ) : ℤ) = -(ma : ℤ) + (mb : ℤ); omega
  · simp [snAdd, snToZ]; omega

lemma snToZ_snMul (a b : SN) : snToZ (snMul a b) = snToZ a * snToZ b := by
  rcases a with ⟨sa, ma⟩; rcases b with ⟨sb, mb⟩
  cases sa <;> cases sb <;> simp [snMul, snToZ]

lemma snToZ_snMulNat (k : ℕ) (a : SN) : snToZ (snMulNat k a) = (k : ℤ) * snToZ a := by
  rcases a with ⟨sa, ma⟩
  cases sa <;> simp [snMulNat, snToZ]

lemma snToZ_snSq (a : SN) : snToZ (snSq a) = snToZ a * snToZ a := by
  rcases a with ⟨sa, ma⟩
  cases sa <;> simp [snSq, snToZ]

lemma snEq_eq_true {a b : SN} (h : snEq a b = true) : snToZ a = snToZ b := by
  rcases a with ⟨sa, ma⟩; rcases b with ⟨sb, mb⟩
  cases sa <;> cases sb <;> simp [snEq, snToZ, Nat.beq_eq] at h ⊢ <;> omega

def evN1 (B : ℕ) : P1 → SN
  | [] => (false, 0)
  | a :: p => snAdd (snOfInt a) (snMulNat B (evN1 B p))

def evN2 (B Bn : ℕ) : P2 → SN
  | [] => (false, 0)
  | a :: p => snAdd (evN1 B a) (snMulNat Bn (evN2 B Bn p))

def evN3 (B Bn : ℕ) (z : SN) : P3 → SN
  | [] => (false, 0)
  | q :: ps => snAdd (evN2 B Bn q) (snMul z (evN3 B Bn z ps))

lemma snToZ_evN1 (B : ℕ) (p : P1) : snToZ (evN1 B p) = evZ1 (B : ℤ) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [evN1, evZ1, snToZ_snAdd, snToZ_snOfInt, snToZ_snMulNat, ih]

lemma snToZ_evN2 (B Bn : ℕ) (p : P2) : snToZ (evN2 B Bn p) = evZ2 (B : ℤ) (Bn : ℤ) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [evN2, evZ2, snToZ_snAdd, snToZ_evN1, snToZ_snMulNat, ih]

lemma snToZ_evN3 (B Bn : ℕ) (z : ℤ) (p : P3) :
    snToZ (evN3 B Bn (snOfInt z) p) = evZ3 (B : ℤ) (Bn : ℤ) z p := by
  induction p with
  | nil => rfl
  | cons q ps ih => simp only [evN3, evZ3, snToZ_snAdd, snToZ_evN2, snToZ_snMul, snToZ_snOfInt, ih]

lemma snToZ_zero : snToZ (false, 0) = 0 := rfl

lemma snToZ_one : snToZ (false, 1) = 1 := rfl

def snNeg (a : SN) : SN := (!a.1, a.2)

def snSub (a b : SN) : SN := snAdd a (snNeg b)

lemma snToZ_snNeg (a : SN) : snToZ (snNeg a) = -snToZ a := by
  rcases a with ⟨sa, ma⟩; cases sa <;> simp [snNeg, snToZ]

lemma snToZ_snSub (a b : SN) : snToZ (snSub a b) = snToZ a - snToZ b := by
  simp [snSub, snToZ_snAdd, snToZ_snNeg, sub_eq_add_neg]

def evSN1 (x : SN) : P1 → SN
  | [] => (false, 0)
  | a :: p => snAdd (snOfInt a) (snMul x (evSN1 x p))

def evSN2 (x y : SN) : P2 → SN
  | [] => (false, 0)
  | a :: p => snAdd (evSN1 x a) (snMul y (evSN2 x y p))

def evSN3 (x y z : SN) : P3 → SN
  | [] => (false, 0)
  | q :: ps => snAdd (evSN2 x y q) (snMul z (evSN3 x y z ps))

lemma snToZ_evSN1 (x : SN) (p : P1) : snToZ (evSN1 x p) = evZ1 (snToZ x) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [evSN1, evZ1, snToZ_snAdd, snToZ_snOfInt, snToZ_snMul, ih]

lemma snToZ_evSN2 (x y : SN) (p : P2) : snToZ (evSN2 x y p) = evZ2 (snToZ x) (snToZ y) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [evSN2, evZ2, snToZ_snAdd, snToZ_evSN1, snToZ_snMul, ih]

lemma snToZ_evSN3 (x y z : SN) (p : P3) :
    snToZ (evSN3 x y z p) = evZ3 (snToZ x) (snToZ y) (snToZ z) p := by
  induction p with
  | nil => rfl
  | cons q ps ih => simp only [evSN3, evZ3, snToZ_snAdd, snToZ_evSN2, snToZ_snMul, ih]

/-! ## Section 2: Kronecker Packing Uniqueness (`P1`, `P2`) & Multi-Slice `P3` Uniqueness -/

lemma abs_evZ1_lt {B : ℤ} (p : P1) (hp : norm1 p < B) : |evZ1 B p| < B ^ p.length := by
  have hB : 0 < B := (norm1_nonneg p).trans_lt hp
  induction p with
  | nil => simp [evZ1]
  | cons a p ih =>
    simp only [norm1] at hp
    have h1 := ih (by linarith [abs_nonneg a])
    have h2 : |a| + 1 ≤ B := by linarith [norm1_nonneg p]
    simp only [evZ1, List.length_cons, pow_succ']
    calc |a + B * evZ1 B p| ≤ |a| + B * |evZ1 B p| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hB]
      _ < B + B * |evZ1 B p| := by linarith
      _ = B * (|evZ1 B p| + 1) := by ring
      _ ≤ B * B ^ p.length := mul_le_mul_of_nonneg_left (by linarith) hB.le

lemma eq_zero_of_add_mul {B a e : ℤ} (ha : |a| < B) (h : a + B * e = 0) : a = 0 ∧ e = 0 := by
  have hB : 0 < B := (abs_nonneg a).trans_lt ha
  have h1 : a = 0 := Int.eq_zero_of_abs_lt_dvd (m := B) ⟨-e, by linarith⟩ ha
  exact ⟨h1, by rw [h1, zero_add] at h; exact (mul_eq_zero.mp h).resolve_left hB.ne'⟩

theorem ev1_eq_zero_of_evZ1 {B : ℤ} (p : P1) (hp : norm1 p < B) (h : evZ1 B p = 0) (x : ℝ) :
    ev1 p x = 0 := by
  induction p with
  | nil => simp [ev1]
  | cons a p ih =>
    simp only [norm1] at hp
    obtain ⟨h1, h2⟩ := eq_zero_of_add_mul (by linarith [norm1_nonneg p]) h
    simp [ev1, h1, ih (by linarith [abs_nonneg a]) h2]

theorem ev2_eq_zero_of_evZ2 {B : ℤ} {n : ℕ} (p : P2) (hp : norm2 p < B) (hn : mlen2 p ≤ n)
    (h : evZ2 B (B ^ n) p = 0) (x y : ℝ) : ev2 p x y = 0 := by
  have hB : 1 ≤ B := by linarith [norm2_nonneg p]
  induction p with
  | nil => simp [ev2]
  | cons a p ih =>
    simp only [norm2] at hp
    simp only [mlen2] at hn
    have ha : norm1 a < B := by linarith [norm2_nonneg p]
    obtain ⟨h1, h2⟩ := eq_zero_of_add_mul
      ((abs_evZ1_lt a ha).trans_le (pow_le_pow_right₀ hB (by omega))) h
    simp [ev2, ev1_eq_zero_of_evZ1 a ha h1, ih (by linarith [norm1_nonneg a]) (by omega) h2]

/-- Slice a `P3` polynomial at an integer `z : ℤ`, yielding a `P2` polynomial in `(x, y)`. -/
def sliceZ (z : ℤ) : P3 → P2
  | [] => []
  | q :: ps => add2 q (smul2 z (sliceZ z ps))

lemma ev2_sliceZ (z : ℤ) (p : P3) (x y : ℝ) : ev2 (sliceZ z p) x y = ev3 p x y (z : ℝ) := by
  induction p with
  | nil => simp [sliceZ, ev2, ev3]
  | cons q ps ih => simp only [sliceZ, ev2_add, ev2_smul, ev3, ih]

lemma evZ2_sliceZ (Bx By z : ℤ) (p : P3) : evZ2 Bx By (sliceZ z p) = evZ3 Bx By z p := by
  have h : ((evZ2 Bx By (sliceZ z p) : ℤ) : ℝ) = ((evZ3 Bx By z p : ℤ) : ℝ) := by
    rw [cast_evZ2, cast_evZ3, ev2_sliceZ]
  exact_mod_cast h

lemma norm2_sliceZ_le {z M : ℤ} (hz : |z| ≤ M) (p : P3) :
    norm2 (sliceZ z p) ≤ norm3At M p := by
  have hM : 0 ≤ M := le_trans (abs_nonneg z) hz
  induction p with
  | nil => simp [sliceZ, norm2, norm3At]
  | cons q ps ih =>
    simp only [sliceZ, norm3At]
    have h1 := norm2_add q (smul2 z (sliceZ z ps))
    rw [norm2_smul] at h1
    have h2 : |z| * norm2 (sliceZ z ps) ≤ M * norm3At M ps :=
      mul_le_mul hz ih (norm2_nonneg _) hM
    linarith

lemma mlen2_sliceZ_le (z : ℤ) (p : P3) : mlen2 (sliceZ z p) ≤ mlen3 p := by
  induction p with
  | nil => simp [sliceZ, mlen2, mlen3]
  | cons q ps ih =>
    simp only [sliceZ, mlen3]
    have h := mlen2_add q (smul2 z (sliceZ z ps))
    rw [mlen2_smul] at h
    omega

/-- Convert a `P3` evaluated at fixed `(x, y)` into a univariate real `Polynomial ℝ` in `z`. -/
noncomputable def toPolyZ (x y : ℝ) : P3 → Polynomial ℝ
  | [] => 0
  | q :: ps => Polynomial.C (ev2 q x y) + Polynomial.X * toPolyZ x y ps

lemma eval_toPolyZ (x y z : ℝ) (p : P3) : (toPolyZ x y p).eval z = ev3 p x y z := by
  induction p with
  | nil => simp [toPolyZ, ev3]
  | cons q ps ih => simp only [toPolyZ, eval_add, eval_C, eval_mul, eval_X, ev3, ih]

lemma natDegree_toPolyZ_lt (x y : ℝ) (p : P3) (hne : toPolyZ x y p ≠ 0) :
    (toPolyZ x y p).natDegree < p.length := by
  induction p with
  | nil => exact absurd rfl hne
  | cons q ps ih =>
    simp only [toPolyZ, List.length_cons] at hne ⊢
    by_cases hps : toPolyZ x y ps = 0
    · rw [hps, mul_zero, add_zero]
      simp [Polynomial.natDegree_C]
    · have hd := ih hps
      have h1 : (Polynomial.C (ev2 q x y)).natDegree < ps.length + 1 := by
        simp [Polynomial.natDegree_C]
      have h2 : (Polynomial.X * toPolyZ x y ps).natDegree < ps.length + 1 := by
        rw [Polynomial.natDegree_X_mul hps]; omega
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2)

/-- If a univariate real polynomial of degree `< zs.length` vanishes on all distinct integers `z ∈ zs`,
    it vanishes identically on `ℝ`! -/
lemma poly_eq_zero_of_eval_int_list (P : Polynomial ℝ) (zs : List ℤ) (hnd : zs.Nodup)
    (hdeg : P ≠ 0 → P.natDegree < zs.length)
    (heval : ∀ z ∈ zs, P.eval (z : ℝ) = 0) : P = 0 := by
  by_contra hne
  have hlt : P.natDegree < zs.length := hdeg hne
  let rs : Finset ℝ := (zs.map (Int.cast : ℤ → ℝ)).toFinset
  have hcard : rs.card = zs.length := by
    have hndR : (zs.map (Int.cast : ℤ → ℝ)).Nodup :=
      hnd.map (fun _ _ h => Int.cast_injective h)
    rw [List.toFinset_card_of_nodup hndR, List.length_map]
  have hsub : rs.val ⊆ P.roots := by
    intro r hr
    rw [Finset.mem_val, List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨z, hz, rfl⟩
    exact (Polynomial.mem_roots hne).mpr (heval z hz)
  have hle : rs.card ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset rs.nodup |>.mpr hsub)
  have hroots : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- **3-Variable Multi-Slice + 2D Kronecker Uniqueness Theorem:**
    If `p : P3` has `p.length ≤ zs.length`, `mlen3 p ≤ n`, `norm3At M p < B`, and
    `evZ3 B (B^n) z p = 0` for every distinct integer `z ∈ zs` (with `|z| ≤ M`),
    then `ev3 p x y z = 0` for ALL `x, y, z : ℝ`! -/
theorem ev3_eq_zero_of_slices {B M : ℤ} {n : ℕ} {zs : List ℤ} (p : P3)
    (hnd : zs.Nodup) (hlen : p.length ≤ zs.length)
    (hM : ∀ z ∈ zs, |z| ≤ M) (hnorm : norm3At M p < B) (hn : mlen3 p ≤ n)
    (heval : ∀ z ∈ zs, evZ3 B (B ^ n) z p = 0) (x y z : ℝ) : ev3 p x y z = 0 := by
  have hzero : toPolyZ x y p = 0 := by
    refine poly_eq_zero_of_eval_int_list (toPolyZ x y p) zs hnd
      (fun hne => lt_of_lt_of_le (natDegree_toPolyZ_lt x y p hne) hlen) ?_
    intro z0 hz0
    rw [eval_toPolyZ, ← ev2_sliceZ]
    refine ev2_eq_zero_of_evZ2 (sliceZ z0 p)
      (lt_of_le_of_lt (norm2_sliceZ_le (hM z0 hz0) p) hnorm)
      (le_trans (mlen2_sliceZ_le z0 p) hn) ?_ x y
    rw [evZ2_sliceZ]
    exact heval z0 hz0
  rw [← eval_toPolyZ, hzero, Polynomial.eval_zero]

/-! ## Section 3: Exact Universal Box Bounds on `Δ_c` and Weight Nonnegativity -/

/-- For any `c ∈ [1/2, 645/1000]` and `(u, v, t) ∈ Δ_c` with `3 + 2(u+v+t) ≥ 0`,
    the elementary symmetric polynomials `(e₁, e₂, e₃)` map into `[-1, 1]³` under
    `X = (4 e₁ - 1) / 7`, `Y = (8 e₂ - 1) / 9`, `Z = (8 e₃ - 1) / 5`. -/
theorem delta_box_bounds {c u v t : ℝ} (hc1 : (1 : ℝ) / 2 ≤ c) (hc2 : c ≤ 645 / 1000)
    (hu1 : -1 ≤ u) (hu2 : u ≤ c) (hv1 : -1 ≤ v) (hv2 : v ≤ c) (ht1 : -1 ≤ t) (ht2 : t ≤ c)
    (hsum3 : 0 ≤ 3 + 2 * (u + v + t)) :
    let e1 := u + v + t
    let e2 := u * v + v * t + t * u
    let e3 := u * v * t
    |(4 * e1 - 1) / 7| ≤ 1 ∧ |(8 * e2 - 1) / 9| ≤ 1 ∧ |(8 * e3 - 1) / 5| ≤ 1 := by
  intro e1 e2 e3
  have he1_lo : -(3 : ℝ) / 2 ≤ e1 := by dsimp [e1]; linarith
  have he1_hi : e1 ≤ 2 := by dsimp [e1]; linarith
  have he2_lo : -1 ≤ e2 := by
    have h1 : 0 ≤ (1 + u) * (1 + v) * (1 + t) := by
      have a : 0 ≤ 1 + u := by linarith
      have b : 0 ≤ 1 + v := by linarith
      have d : 0 ≤ 1 + t := by linarith
      positivity
    have h2 : 0 ≤ (1 - u) * (1 - v) * (1 - t) := by
      have a : 0 ≤ 1 - u := by linarith
      have b : 0 ≤ 1 - v := by linarith
      have d : 0 ≤ 1 - t := by linarith
      positivity
    dsimp [e2]; linarith
  have he2_hi : e2 ≤ 5 / 4 := by
    have hsq : 0 ≤ (u - v) ^ 2 + (v - t) ^ 2 + (t - u) ^ 2 := by positivity
    have h3e2 : 3 * e2 ≤ e1 ^ 2 := by dsimp [e1, e2]; linarith
    have he1_sq : e1 ^ 2 ≤ (3 * c) ^ 2 := by
      have h1 : -(3 * c) ≤ e1 := by linarith
      have h2 : e1 ≤ 3 * c := by dsimp [e1]; linarith
      nlinarith
    have hc_sq : (3 * c) ^ 2 ≤ 15 / 4 := by nlinarith
    linarith
  have he3_hi : e3 ≤ 3 / 4 := by
    have hle1 : ∀ a b : ℝ, -1 ≤ a → a ≤ c → -1 ≤ b → b ≤ c → a * b ≤ 1 := by
      intro a b ha1 ha2 hb1 hb2; nlinarith
    by_cases hu0 : 0 ≤ u
    · by_cases hv0 : 0 ≤ v
      · by_cases ht0 : 0 ≤ t
        · have huv : u * v ≤ c * c := mul_le_mul hu2 hv2 hv0 (by linarith)
          have h1 : u * v * t ≤ c * c * c := mul_le_mul huv ht2 ht0 (by positivity)
          have h2 : c * c * c ≤ 3 / 4 := by nlinarith
          dsimp [e3]; linarith
        · have h1 : u * v * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu0 hv0) (by linarith)
          dsimp [e3]; linarith
      · by_cases ht0 : 0 ≤ t
        · have h1 : u * v * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)) ht0
          dsimp [e3]; linarith
        · have hvt : v * t ≤ 1 := hle1 v t hv1 hv2 ht1 ht2
          have hvt0 : 0 ≤ v * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have h1 : u * (v * t) ≤ c * 1 := mul_le_mul hu2 hvt hvt0 (by linarith)
          dsimp [e3]; linarith
    · by_cases hv0 : 0 ≤ v
      · by_cases ht0 : 0 ≤ t
        · have h1 : u * v * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv0) ht0
          dsimp [e3]; linarith
        · have hut : u * t ≤ 1 := hle1 u t hu1 hu2 ht1 ht2
          have hut0 : 0 ≤ u * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have h1 : v * (u * t) ≤ c * 1 := mul_le_mul hv2 hut hut0 (by linarith)
          dsimp [e3]; linarith
      · by_cases ht0 : 0 ≤ t
        · have huv : u * v ≤ 1 := hle1 u v hu1 hu2 hv1 hv2
          have huv0 : 0 ≤ u * v := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have h1 : t * (u * v) ≤ c * 1 := mul_le_mul ht2 huv huv0 (by linarith)
          dsimp [e3]; linarith
        · have huv0 : 0 ≤ u * v := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have h1 : u * v * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos huv0 (by linarith)
          dsimp [e3]; linarith
  have he3_lo : -(1 : ℝ) / 2 ≤ e3 := by
    have hc2_le : c ^ 2 ≤ 1 / 2 := by nlinarith
    by_cases hu0 : 0 ≤ u
    · by_cases hv0 : 0 ≤ v
      · by_cases ht0 : 0 ≤ t
        · have : 0 ≤ u * v * t := by positivity
          dsimp [e3]; linarith
        · have huv : u * v ≤ c ^ 2 := by nlinarith
          have huv0 : 0 ≤ u * v := mul_nonneg hu0 hv0
          have h1 : -(c ^ 2) ≤ u * v * t := by
            have : (u * v) * (-t) ≤ c ^ 2 * 1 := mul_le_mul huv (by linarith) (by linarith) (by positivity)
            linarith
          dsimp [e3]; linarith
      · by_cases ht0 : 0 ≤ t
        · have hut : u * t ≤ c ^ 2 := by nlinarith
          have h1 : -(c ^ 2) ≤ u * v * t := by
            have : (u * t) * (-v) ≤ c ^ 2 * 1 := mul_le_mul hut (by linarith) (by linarith) (by positivity)
            linarith
          dsimp [e3]; linarith
        · have : 0 ≤ u * v * t :=
            mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)) (by linarith)
          dsimp [e3]; linarith
    · by_cases hv0 : 0 ≤ v
      · by_cases ht0 : 0 ≤ t
        · have hvt : v * t ≤ c ^ 2 := by nlinarith
          have h1 : -(c ^ 2) ≤ u * v * t := by
            have : (v * t) * (-u) ≤ c ^ 2 * 1 := mul_le_mul hvt (by linarith) (by linarith) (by positivity)
            linarith
          dsimp [e3]; linarith
        · have : 0 ≤ u * v * t := by
            have h : 0 ≤ (-u) * v * (-t) := mul_nonneg (mul_nonneg (by linarith) hv0) (by linarith)
            linarith
          dsimp [e3]; linarith
      · by_cases ht0 : 0 ≤ t
        · have : 0 ≤ u * v * t := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) ht0
          dsimp [e3]; linarith
        · -- All three negative: `u, v, t < 0` and `-u - v - t ≤ 3/2`, so `(-u)(-v)(-t) ≤ (1/2)^3 = 1/8`!
          have a : 0 ≤ -u := by linarith
          have b : 0 ≤ -v := by linarith
          have d : 0 ≤ -t := by linarith
          have hsum : (-u) + (-v) + (-t) ≤ 3 / 2 := by linarith
          -- Elementary AM-GM for 3 nonneg reals: `27 * a * b * d ≤ (a + b + d)^3`
          have hamgm : 27 * (-u) * (-v) * (-t) ≤ ((-u) + (-v) + (-t)) ^ 3 := by
            have h1 : 0 ≤ (-u + -v + -t) * ((-u - -v) ^ 2 + (-v - -t) ^ 2 + (-t - -u) ^ 2) := by
              positivity
            -- Exact SOS identity for 2 * ((a + b + d)^3 - 27 a b d) ≥ 0 (a, b, d ≥ 0):
            have hident : 2 * (((-u) + (-v) + (-t)) ^ 3 - 27 * (-u) * (-v) * (-t)) =
                ((-u) + (-v) + (-t)) * ((-u - -v) ^ 2 + (-v - -t) ^ 2 + (-t - -u) ^ 2) +
                6 * ((-u) * (-v - -t) ^ 2 + (-v) * (-t - -u) ^ 2 + (-t) * (-u - -v) ^ 2) := by ring
            have hpos : 0 ≤ ((-u) + (-v) + (-t)) * ((-u - -v) ^ 2 + (-v - -t) ^ 2 + (-t - -u) ^ 2) +
                6 * ((-u) * (-v - -t) ^ 2 + (-v) * (-t - -u) ^ 2 + (-t) * (-u - -v) ^ 2) := by positivity
            linarith
          have hcub : ((-u) + (-v) + (-t)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by linarith) hsum 3
          dsimp [e3]; linarith
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- Nonnegativity of all 5 Schmüdgen weights `W₀..W₄`, the discriminant `Δ²`, and the 2D irrep quadratic form. -/
lemma schmudgen_weights_nonneg {c u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ c) (hv1 : -1 ≤ v) (hv2 : v ≤ c) (ht1 : -1 ≤ t) (ht2 : t ≤ c)
    (hgram : 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) :
    let e1 := u + v + t
    let e2 := u * v + v * t + t * u
    let e3 := u * v * t
    0 ≤ (1 : ℝ) ∧
    0 ≤ 3 * c + (c - 1) * e1 - e1 ^ 2 + 2 * e2 ∧
    0 ≤ 3 * c ^ 2 + 2 * c * (c - 1) * e1 - 2 * c * e1 ^ 2 + (4 * c + (c - 1) ^ 2) * e2
        - (c - 1) * e1 * e2 + 3 * (c - 1) * e3 + e2 ^ 2 - 2 * e1 * e3 ∧
    0 ≤ (1 + e1 + e2 + e3) * (c ^ 3 - c ^ 2 * e1 + c * e2 - e3) ∧
    0 ≤ 1 + 2 * e3 - e1 ^ 2 + 2 * e2 := by
  intro e1 e2 e3
  have pu : 0 ≤ (u + 1) * (c - u) := mul_nonneg (by linarith) (by linarith)
  have pv : 0 ≤ (v + 1) * (c - v) := mul_nonneg (by linarith) (by linarith)
  have pt : 0 ≤ (t + 1) * (c - t) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have h : 3 * c + (c - 1) * e1 - e1 ^ 2 + 2 * e2 =
        (u + 1) * (c - u) + (v + 1) * (c - v) + (t + 1) * (c - t) := by dsimp [e1, e2]; ring
    rw [h]; linarith
  · have h : 3 * c ^ 2 + 2 * c * (c - 1) * e1 - 2 * c * e1 ^ 2 + (4 * c + (c - 1) ^ 2) * e2
        - (c - 1) * e1 * e2 + 3 * (c - 1) * e3 + e2 ^ 2 - 2 * e1 * e3 =
        ((u + 1) * (c - u)) * ((v + 1) * (c - v)) +
        ((v + 1) * (c - v)) * ((t + 1) * (c - t)) +
        ((t + 1) * (c - t)) * ((u + 1) * (c - u)) := by dsimp [e1, e2, e3]; ring
    rw [h]; nlinarith
  · have h : (1 + e1 + e2 + e3) * (c ^ 3 - c ^ 2 * e1 + c * e2 - e3) =
        ((u + 1) * (c - u)) * ((v + 1) * (c - v)) * ((t + 1) * (c - t)) := by dsimp [e1, e2, e3]; ring
    rw [h]; positivity
  · have h : 1 + 2 * e3 - e1 ^ 2 + 2 * e2 = 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 := by
      dsimp [e1, e2, e3]; ring
    rw [h]; exact hgram

lemma disc_nonneg (u v t : ℝ) :
    let e1 := u + v + t
    let e2 := u * v + v * t + t * u
    let e3 := u * v * t
    0 ≤ e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3 := by
  intro e1 e2 e3
  have h : e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3 =
      ((u - v) * (v - t) * (t - u)) ^ 2 := by dsimp [e1, e2, e3]; ring
  rw [h]; positivity

lemma irrep2_nonneg (u v t p q : ℝ) :
    let e1 := u + v + t
    let e2 := u * v + v * t + t * u
    let e3 := u * v * t
    0 ≤ 2 * (e1 ^ 2 - 3 * e2) * p ^ 2 + 2 * (9 * e3 - e1 * e2) * p * q
        + 2 * (e2 ^ 2 - 3 * e1 * e3) * q ^ 2 := by
  intro e1 e2 e3
  have h : 2 * (e1 ^ 2 - 3 * e2) * p ^ 2 + 2 * (9 * e3 - e1 * e2) * p * q
      + 2 * (e2 ^ 2 - 3 * e1 * e3) * q ^ 2 =
      (1 / 2 : ℝ) * ((2 * u - v - t) * p + (2 * v * t - u * t - u * v) * q) ^ 2 +
      (3 / 2 : ℝ) * ((v - t) * p + (u * t - u * v) * q) ^ 2 := by dsimp [e1, e2, e3]; ring
  rw [h]; positivity

/-! ## Section 4: Integer Polynomial Builders for Chebyshev, Legendre, and `Q_k` -/

/-- Exact integer Chebyshev polynomial `T_n(x)` as `P1`. -/
def chebPoly1 : ℕ → P1
  | 0 => [1]
  | 1 => [0, 1]
  | n + 2 => add1 (smul1 2 (0 :: chebPoly1 (n + 1))) (smul1 (-1) (chebPoly1 n))

lemma ev1_chebPoly1 (n : ℕ) (x : ℝ) : ev1 (chebPoly1 n) x = chebT n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebPoly1, ev1, chebT]
    | 1 => simp [chebPoly1, ev1, chebT]
    | m + 2 =>
      simp only [chebPoly1, ev1_add, ev1_smul, ev1, chebT, Int.cast_zero, zero_add]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

/-- Exact factorial-scaled Legendre polynomial `n! * P_n(x)` as `P1` (all integer coefficients!). -/
def legPolyFact : ℕ → P1
  | 0 => [1]
  | 1 => [0, 1]
  | n + 2 => add1 (smul1 (2 * (n : ℤ) + 3) (0 :: legPolyFact (n + 1)))
                  (smul1 (-(((n : ℤ) + 1) * ((n : ℤ) + 1))) (legPolyFact n))

lemma ev1_legPolyFact (n : ℕ) (x : ℝ) :
    ev1 (legPolyFact n) x = (Nat.factorial n : ℝ) * legP n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [legPolyFact, ev1, legP]
    | 1 => simp [legPolyFact, ev1, legP]
    | m + 2 =>
      simp only [legPolyFact, ev1_add, ev1_smul, ev1, legP, Int.cast_zero, zero_add]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hfac1 : (Nat.factorial (m + 2) : ℝ) = ((m : ℝ) + 2) * (Nat.factorial (m + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      rw [hfac1, hfac2]
      push_cast
      field_simp [hm2]; ring

/-- Linear-time tail-recursive integer evaluator for Chebyshev `T_n(x)`. -/
def chebTZ_go (x : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, a, _ => a
  | n + 1, a, b => chebTZ_go x n b (2 * x * b - a)

/-- Direct linear-time integer evaluation of `chebT n x` at `x : ℤ`. -/
def chebTZ (x : ℤ) (n : ℕ) : ℤ := chebTZ_go x n 1 x

lemma cast_chebTZ_go (x : ℤ) : ∀ (n k : ℕ) (a b : ℤ),
    (a : ℝ) = chebT k (x : ℝ) → (b : ℝ) = chebT (k + 1) (x : ℝ) →
    ((chebTZ_go x n a b : ℤ) : ℝ) = chebT (k + n) (x : ℝ)
  | 0, _, _, _, ha, _ => by simpa [chebTZ_go] using ha
  | n + 1, k, a, b, ha, hb => by
    simp only [chebTZ_go]
    have hstep : ((2 * x * b - a : ℤ) : ℝ) = chebT ((k + 1) + 1) (x : ℝ) := by
      simp only [chebT, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ha, hb]
    have h := cast_chebTZ_go x n (k + 1) b (2 * x * b - a) hb hstep
    rwa [show k + 1 + n = k + (n + 1) by omega] at h

lemma cast_chebTZ (x : ℤ) (n : ℕ) : ((chebTZ x n : ℤ) : ℝ) = chebT n (x : ℝ) := by
  simpa [chebTZ] using cast_chebTZ_go x n 0 1 x (by simp [chebT]) (by simp [chebT])

/-- Linear-time tail-recursive integer evaluator for `Qk k u v t`. -/
def QkZ_go (tuv w : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, a, _ => a
  | n + 1, a, b => QkZ_go tuv w n b (2 * tuv * b - w * a)

/-- Direct linear-time integer evaluation of `Qk k u v t` at `u v t : ℤ`. -/
def QkZ (u v t : ℤ) (k : ℕ) : ℤ :=
  QkZ_go (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2)) k 1 (t - u * v)

lemma cast_QkZ_go (u v t : ℤ) : ∀ (n k : ℕ) (a b : ℤ),
    (a : ℝ) = Qk k (u : ℝ) (v : ℝ) (t : ℝ) → (b : ℝ) = Qk (k + 1) (u : ℝ) (v : ℝ) (t : ℝ) →
    ((QkZ_go (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2)) n a b : ℤ) : ℝ) = Qk (k + n) (u : ℝ) (v : ℝ) (t : ℝ)
  | 0, _, _, _, ha, _ => by simpa [QkZ_go] using ha
  | n + 1, k, a, b, ha, hb => by
    simp only [QkZ_go]
    have hstep : ((2 * (t - u * v) * b - (1 - u ^ 2) * (1 - v ^ 2) * a : ℤ) : ℝ) =
        Qk ((k + 1) + 1) (u : ℝ) (v : ℝ) (t : ℝ) := by
      simp only [Qk, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, ha, hb]
    have h := cast_QkZ_go u v t n (k + 1) b (2 * (t - u * v) * b - (1 - u ^ 2) * (1 - v ^ 2) * a) hb hstep
    rwa [show k + 1 + n = k + (n + 1) by omega] at h

lemma cast_QkZ (u v t : ℤ) (k : ℕ) :
    ((QkZ u v t k : ℤ) : ℝ) = Qk k (u : ℝ) (v : ℝ) (t : ℝ) := by
  simpa [QkZ] using cast_QkZ_go u v t k 0 1 (t - u * v) (by simp [Qk]) (by simp [Qk])

/-- Pure-`Nat` sign-magnitude linear-time evaluator for `chebT n x`. -/
def chebTSN_go (x2 : SN) : ℕ → SN → SN → SN
  | 0, a, _ => a
  | n + 1, a, b => chebTSN_go x2 n b (snSub (snMul x2 b) a)

def chebTSN (x : SN) (n : ℕ) : SN := chebTSN_go (snMulNat 2 x) n (false, 1) x

lemma snToZ_chebTSN_go (x : ℤ) : ∀ (n : ℕ) (a b : SN),
    snToZ (chebTSN_go (snMulNat 2 (snOfInt x)) n a b) = chebTZ_go x n (snToZ a) (snToZ b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [chebTSN_go, chebTZ_go]
    rw [snToZ_chebTSN_go x n b (snSub (snMul (snMulNat 2 (snOfInt x)) b) a)]
    simp only [snToZ_snSub, snToZ_snMul, snToZ_snMulNat, snToZ_snOfInt, Nat.cast_ofNat]

lemma snToZ_chebTSN (x : ℤ) (n : ℕ) : snToZ (chebTSN (snOfInt x) n) = chebTZ x n := by
  rw [chebTSN, chebTZ, snToZ_chebTSN_go, snToZ_one, snToZ_snOfInt]

/-- Pure-`Nat` sign-magnitude linear-time evaluator for `Qk k u v t`. -/
def QkSN_go (tuv2 w : SN) : ℕ → SN → SN → SN
  | 0, a, _ => a
  | n + 1, a, b => QkSN_go tuv2 w n b (snSub (snMul tuv2 b) (snMul w a))

def QkSN (u v t : SN) (k : ℕ) : SN :=
  let tuv := snSub t (snMul u v)
  let w := snMul (snSub (false, 1) (snSq u)) (snSub (false, 1) (snSq v))
  QkSN_go (snMulNat 2 tuv) w k (false, 1) tuv

lemma snToZ_QkSN (u v t : ℤ) (k : ℕ) :
    snToZ (QkSN (snOfInt u) (snOfInt v) (snOfInt t) k) = QkZ u v t k := by
  have hrec : ∀ (tuv2 w : SN), snToZ tuv2 = 2 * (t - u * v) →
      snToZ w = (1 - u ^ 2) * (1 - v ^ 2) →
      ∀ (n : ℕ) (a b : SN),
        snToZ (QkSN_go tuv2 w n a b) = QkZ_go (t - u * v) ((1 - u ^ 2) * (1 - v ^ 2)) n (snToZ a) (snToZ b) := by
    intro tuv2 w htuv hw n
    induction n with
    | zero => intro a b; rfl
    | succ n ih =>
      intro a b
      simp only [QkSN_go, QkZ_go]
      rw [ih]
      simp only [snToZ_snSub, snToZ_snMul, htuv, hw]
  unfold QkSN QkZ
  rw [hrec]
  · rw [snToZ_one, snToZ_snSub, snToZ_snMul, snToZ_snOfInt, snToZ_snOfInt, snToZ_snOfInt]
  · simp only [snToZ_snMulNat, snToZ_snSub, snToZ_snMul, snToZ_snOfInt, Nat.cast_ofNat]
  · simp only [snToZ_snMul, snToZ_snSub, snToZ_snSq, snToZ_snOfInt, snToZ_one]
    ring

/-! ## Section 5: Pure-Algebra Taylor Enclosure for `Real.cos` (Degree-Angle Conversion) -/

/-- Upper bound on `Real.cos x` from the degree-8 alternating Taylor series for `0 ≤ x ≤ 2`:
    `cos x ≤ 1 - x²/2 + x⁴/24 - x⁶/720 + x⁸/40320`. -/
lemma cos_le_taylor8 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hstep : ∀ (t : ℝ), 0 ≤ t → ∀ (f f' : ℝ → ℝ), (∀ s, HasDerivAt f (f' s) s) →
      (∀ s ∈ Set.Icc 0 t, 0 ≤ f' s) → 0 ≤ f 0 → 0 ≤ f t := by
    intro t ht f f' hd hnn hf0
    by_cases ht0 : t = 0
    · rw [ht0]; exact hf0
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
      have hnn_c : 0 ≤ f' c := hnn c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hdiff : 0 ≤ (f t - f 0) / (t - 0) := by linarith
      have hft : 0 ≤ f t - f 0 := by
        have := mul_nonneg hdiff (sub_nonneg.mpr ht)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))] at this
      linarith
  have hpow : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * s ^ (n - 1)) s := fun n s => by
    have := hasDerivAt_pow n s
    exact this
  have h0 : ∀ t, 0 ≤ 1 - Real.cos t := fun t => by linarith [Real.cos_le_one t]
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht => by
    refine hstep t ht (fun s => s - Real.sin s) (fun s => 1 - Real.cos s)
      (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
      (fun s _ => h0 s) (by simp)
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht => by
    refine hstep t ht (fun s => Real.cos s - (1 - s ^ 2 / 2)) (fun s => s - Real.sin s)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hpow 2 s).div_const 2))
        convert this using 1; norm_num; ring)
      (fun s hs => h1 s hs.1) (by simp)
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht => by
    refine hstep t ht (fun s => Real.sin s - (s - s ^ 3 / 6)) (fun s => Real.cos s - (1 - s ^ 2 / 2))
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).sub ((hpow 3 s).div_const 6))
        convert this using 1; norm_num; ring)
      (fun s hs => h2 s hs.1) (by simp)
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht => by
    refine hstep t ht (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (fun s => Real.sin s - (s - s ^ 3 / 6))
      (fun s => by
        have := (((hasDerivAt_const s (1 : ℝ)).sub ((hpow 2 s).div_const 2)).add
          ((hpow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
        convert this using 1; norm_num; ring)
      (fun s hs => h3 s hs.1) (by simp)
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht => by
    refine hstep t ht (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (fun s => by
        have := (((hasDerivAt_id' s).sub ((hpow 3 s).div_const 6)).add
          ((hpow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
        convert this using 1; norm_num; ring)
      (fun s hs => h4 s hs.1) (by simp)
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht => by
    refine hstep t ht (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (fun s => by
        have := (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
          ((hpow 2 s).div_const 2)).add ((hpow 4 s).div_const 24)).sub ((hpow 6 s).div_const 720))
        convert this using 1; norm_num; ring)
      (fun s hs => h5 s hs.1) (by simp)
  have h7 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht => by
    refine hstep t ht (fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
      (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (fun s => by
        have := (Real.hasDerivAt_sin s).sub ((((hasDerivAt_id' s).sub
          ((hpow 3 s).div_const 6)).add ((hpow 5 s).div_const 120)).sub ((hpow 7 s).div_const 5040))
        convert this using 1; norm_num; ring)
      (fun s hs => h6 s hs.1) (by simp)
  have h8 : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := by
    refine hstep x hx0 (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s)
      (fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
      (fun s => by
        have := (((((hasDerivAt_const s (1 : ℝ)).sub ((hpow 2 s).div_const 2)).add
          ((hpow 4 s).div_const 24)).sub ((hpow 6 s).div_const 720)).add
          ((hpow 8 s).div_const 40320)).sub (Real.hasDerivAt_cos s)
        convert this using 1; norm_num; ring)
      (fun s hs => h7 s hs.1) (by simp)
  have _ := hx2
  linarith

/-- If `c < d ≤ 1` and `Real.cos θ ≤ c` with `0 ≤ θ ≤ π`, then `Real.arccos d < θ`! -/
lemma arccos_lt_of_cos_le {c d θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hcos : Real.cos θ ≤ c) (hd : c < d) (hd1 : d ≤ 1) : Real.arccos d < θ := by
  rw [← Real.arccos_cos hθ0 hθpi]
  exact Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos θ]) (lt_of_le_of_lt hcos hd) hd1

end TammesBV

end
