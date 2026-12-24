/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Core Bachoc–Vallentin Three-Point Semidefinite Programming Bound on `S²`

Proves from first principles (no spherical-harmonic representation theory imports):
1. Positive semidefiniteness of the matrix-valued three-point zonal kernels (and their rank-one contractions) on `S²`
   via an explicit orthonormal tangent frame `x^⊥ ≅ ℂ`.
2. The algebraic Legendre addition theorem on `S²`, yielding positive semidefiniteness of every
   two-point Legendre kernel `P_k(⟨x, y⟩)`.
3. The Master Bachoc–Vallentin three-point spherical code upper bound theorem on `S²`.
-/

@[expose] public section

namespace TammesBV

open scoped BigOperators ComplexConjugate

/-! ### Geometry of the unit sphere `S² ⊂ ℝ³` -/

abbrev Vec3 := ℝ × ℝ × ℝ

def dot3 (a b : Vec3) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def OnUnitSphere (x : Vec3) : Prop := dot3 x x = 1

lemma dot3_comm (a b : Vec3) : dot3 a b = dot3 b a := by
  unfold dot3; ring

lemma dot3_self_nonneg (a : Vec3) : 0 ≤ dot3 a a := by
  unfold dot3
  nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]

lemma dot3_le_one {x y : Vec3} (hx : OnUnitSphere x) (hy : OnUnitSphere y) :
    dot3 x y ≤ 1 := by
  unfold OnUnitSphere dot3 at hx hy
  unfold dot3
  nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]

lemma neg_one_le_dot3 {x y : Vec3} (hx : OnUnitSphere x) (hy : OnUnitSphere y) :
    -1 ≤ dot3 x y := by
  unfold OnUnitSphere dot3 at hx hy
  unfold dot3
  nlinarith [sq_nonneg (x.1 + y.1), sq_nonneg (x.2.1 + y.2.1), sq_nonneg (x.2.2 + y.2.2)]

/-- Gram determinant identity: for unit vectors `x, y, z ∈ S²`,
    `1 + 2 u v t - u² - v² - t² ≥ 0`. -/
lemma gram3_nonneg {x y z : Vec3} (hx : OnUnitSphere x) (hy : OnUnitSphere y) (hz : OnUnitSphere z) :
    0 ≤ 1 + 2 * dot3 x y * dot3 x z * dot3 y z
        - (dot3 x y) ^ 2 - (dot3 x z) ^ 2 - (dot3 y z) ^ 2 := by
  unfold OnUnitSphere dot3 at hx hy hz
  unfold dot3
  set d := x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1)
         - x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1)
         + x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)
  have hdet : d ^ 2 =
      (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) * (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) *
        (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)
      + 2 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) *
            (x.1 * z.1 + x.2.1 * z.2.1 + x.2.2 * z.2.2) *
            (y.1 * z.1 + y.2.1 * z.2.1 + y.2.2 * z.2.2)
      - (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) * (y.1 * z.1 + y.2.1 * z.2.1 + y.2.2 * z.2.2) ^ 2
      - (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) * (x.1 * z.1 + x.2.1 * z.2.1 + x.2.2 * z.2.2) ^ 2
      - (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) ^ 2 := by
    dsimp only [d]; ring
  have h1 : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := by linarith
  have h2 : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = 1 := by linarith
  have h3 : z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = 1 := by linarith
  rw [h1, h2, h3] at hdet
  nlinarith [sq_nonneg d]

/-! ### Chebyshev polynomials `T_k`, Legendre polynomials `P_k`, and 3-point kernels `Q_k` -/

def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * chebT (k + 1) x - chebT k x

lemma chebT_one (k : ℕ) : chebT k 1 = 1 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [chebT]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

noncomputable def legP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => ((2 * (k : ℝ) + 3) * x * legP (k + 1) x - ((k : ℝ) + 1) * legP k x) / ((k : ℝ) + 2)

lemma legP_one (k : ℕ) : legP k 1 = 1 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [legP]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring

def Qk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, u, v, t => t - u * v
  | k + 2, u, v, t =>
      2 * (t - u * v) * Qk (k + 1) u v t - (1 - u ^ 2) * (1 - v ^ 2) * Qk k u v t

lemma Qk_symm (k : ℕ) (u v t : ℝ) : Qk k u v t = Qk k v u t := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [Qk]; ring
    | m + 2 =>
      simp only [Qk]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

lemma Qk_one_left (k : ℕ) (hk : 1 ≤ k) (v : ℝ) : Qk k 1 v v = 0 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [Qk]
    | 2 => simp [Qk]
    | m + 3 =>
      simp only [Qk]
      ring

lemma Qk_one_right (k : ℕ) (hk : 1 ≤ k) (u : ℝ) : Qk k u 1 u = 0 := by
  rw [Qk_symm]; exact Qk_one_left k hk u

lemma Qk_diag (k : ℕ) (w : ℝ) : Qk k w w 1 = (1 - w ^ 2) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Qk]
    | 1 => simp [Qk]; ring
    | m + 2 =>
      simp only [Qk]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-! ### Complex-plane representation of `Q_k` and 3-point PSD property -/

lemma re_pow_recurrence (z : ℂ) (k : ℕ) :
    (z ^ (k + 2)).re = 2 * z.re * (z ^ (k + 1)).re - Complex.normSq z * (z ^ k).re := by
  have h1 : z ^ (k + 2) = z * z * z ^ k := by ring
  have h2 : z ^ (k + 1) = z * z ^ k := by ring
  rw [h1, h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

lemma Qk_eq_re_conj_mul {u v t : ℝ} {wy wz : ℂ}
    (hwy : Complex.normSq wy = 1 - u ^ 2)
    (hwz : Complex.normSq wz = 1 - v ^ 2)
    (hre : (star wy * wz).re = t - u * v) (k : ℕ) :
    Qk k u v t = (star (wy ^ k) * wz ^ k).re := by
  have hpow : ∀ n : ℕ, star (wy ^ n) * wz ^ n = (star wy * wz) ^ n := by
    intro n; rw [star_pow, mul_pow]
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Qk]
    | 1 => simpa [Qk] using hre.symm
    | m + 2 =>
      simp only [Qk]
      rw [ih (m + 1) (by omega), ih m (by omega), hpow (m + 2), hpow (m + 1), hpow m]
      rw [re_pow_recurrence (star wy * wz) m]
      have hns : Complex.normSq (star wy * wz) = (1 - u ^ 2) * (1 - v ^ 2) := by
        rw [map_mul, Complex.star_def, Complex.normSq_conj, hwy, hwz]
      rw [hre, hns]

/-- Explicit orthonormal tangent frame `(e₁, e₂)` for `x^⊥` on `S²`. -/
noncomputable def tangentCoord (x y : Vec3) : ℂ :=
  if x.1 ^ 2 + x.2.1 ^ 2 = 0 then
    ⟨y.1, y.2.1⟩
  else
    let r := Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2)
    ⟨(-x.2.1 * y.1 + x.1 * y.2.1) / r,
     (x.1 * x.2.2 * y.1 + x.2.1 * x.2.2 * y.2.1 - (x.1 ^ 2 + x.2.1 ^ 2) * y.2.2) / r⟩

lemma tangentCoord_normSq {x y : Vec3} (hx : OnUnitSphere x) (hy : OnUnitSphere y) :
    Complex.normSq (tangentCoord x y) = 1 - (dot3 x y) ^ 2 := by
  unfold OnUnitSphere dot3 at hx hy
  unfold tangentCoord dot3
  split_ifs with h
  · have hx1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
    have hx2 : x.2.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
    rw [Complex.normSq_apply]
    simp only [hx1, hx2, zero_mul, zero_add] at hx ⊢
    linear_combination y.2.2 ^ 2 * hx + hy
  · have hpos : 0 < x.1 ^ 2 + x.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr : Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2) ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 := Real.sq_sqrt hpos.le
    have hrne : Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [Complex.normSq_apply]
    simp only
    have h1 : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := by linarith
    have h2 : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = 1 := by linarith
    field_simp [hrne]
    rw [hr]
    linear_combination (y.1 * x.1 + y.2.1 * x.2.1) ^ 2 * h1 + (x.1 ^ 2 + x.2.1 ^ 2) * h2
      + (x.1 ^ 2 + x.2.1 ^ 2) * y.2.2 ^ 2 * h1

lemma tangentCoord_re_inner {x y z : Vec3} (hx : OnUnitSphere x) :
    (star (tangentCoord x y) * tangentCoord x z).re = dot3 y z - dot3 x y * dot3 x z := by
  unfold OnUnitSphere dot3 at hx
  unfold tangentCoord dot3
  split_ifs with h
  · have hx1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
    have hx2 : x.2.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hx1, hx2,
      zero_mul, zero_add] at hx ⊢
    linear_combination y.2.2 * z.2.2 * hx
  · have hpos : 0 < x.1 ^ 2 + x.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr : Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2) ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 := Real.sq_sqrt hpos.le
    have hrne : Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have h1 : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := by linarith
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp [hrne]
    rw [hr]
    linear_combination ((y.1 * x.1 + y.2.1 * x.2.1) * (z.1 * x.1 + z.2.1 * x.2.1)
      + (x.1 ^ 2 + x.2.1 ^ 2) * y.2.2 * z.2.2) * h1

lemma Qk_on_sphere {x y z : Vec3} (hx : OnUnitSphere x) (hy : OnUnitSphere y) (hz : OnUnitSphere z)
    (k : ℕ) :
    Qk k (dot3 x y) (dot3 x z) (dot3 y z) =
      (star (tangentCoord x y ^ k) * tangentCoord x z ^ k).re :=
  Qk_eq_re_conj_mul (tangentCoord_normSq hx hy) (tangentCoord_normSq hx hz)
    (tangentCoord_re_inner hx) k

lemma three_point_pole_nonneg {N : ℕ} (pts : Fin N → Vec3) (hs : ∀ i, OnUnitSphere (pts i))
    (x : Vec3) (hx : OnUnitSphere x) (k : ℕ) (f : Fin N → ℝ) :
    0 ≤ ∑ j : Fin N, ∑ m : Fin N,
      f j * f m * Qk k (dot3 x (pts j)) (dot3 x (pts m)) (dot3 (pts j) (pts m)) := by
  let S : ℂ := ∑ j : Fin N, (f j : ℂ) * tangentCoord x (pts j) ^ k
  have hS : (star S * S).re =
      ∑ j : Fin N, ∑ m : Fin N,
        f j * f m * Qk k (dot3 x (pts j)) (dot3 x (pts m)) (dot3 (pts j) (pts m)) := by
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Qk_on_sphere hx (hs j) (hs m) k]
    have hmul : star ((f j : ℂ) * tangentCoord x (pts j) ^ k) * ((f m : ℂ) * tangentCoord x (pts m) ^ k) =
        ((f j * f m : ℝ) : ℂ) * (star (tangentCoord x (pts j) ^ k) * tangentCoord x (pts m) ^ k) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [← hS]
  have hns : (star S * S).re = Complex.normSq S := by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hns]
  exact Complex.normSq_nonneg S

lemma three_point_rank1_nonneg {N : ℕ} (pts : Fin N → Vec3) (hs : ∀ i, OnUnitSphere (pts i))
    (k r : ℕ) (v : Fin r → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N,
      (∑ a : Fin r, v a * chebT a.1 (dot3 (pts i) (pts j))) *
      (∑ b : Fin r, v b * chebT b.1 (dot3 (pts i) (pts m))) *
      Qk k (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m)) :=
  Finset.sum_nonneg fun i _ =>
    three_point_pole_nonneg pts hs (pts i) (hs i) k (fun j => ∑ a : Fin r, v a * chebT a.1 (dot3 (pts i) (pts j)))

/-! ### Two-point Legendre PSD property via the algebraic Legendre addition theorem -/

section LegendreAddition

open Polynomial

/-- Legendre polynomials as elements of `ℝ[X]`. -/
noncomputable def legPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | k + 2 => C ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * X * legPoly (k + 1)
             - C (((k : ℝ) + 1) / ((k : ℝ) + 2)) * legPoly k

lemma eval_legPoly (k : ℕ) (x : ℝ) : (legPoly k).eval x = legP k x := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [legPoly, legP]
    | 1 => simp [legPoly, legP]
    | m + 2 =>
      simp only [legPoly, legP, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp

lemma legPoly_recurrence (k : ℕ) :
    C ((k : ℝ) + 2) * legPoly (k + 2) =
      C (2 * (k : ℝ) + 3) * X * legPoly (k + 1) - C ((k : ℝ) + 1) * legPoly k := by
  simp only [legPoly]
  have hne : (k : ℝ) + 2 ≠ 0 := by positivity
  have h1 : C ((k : ℝ) + 2) * C ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) = C (2 * (k : ℝ) + 3) := by
    rw [← map_mul]; congr 1; field_simp
  have h2 : C ((k : ℝ) + 2) * C (((k : ℝ) + 1) / ((k : ℝ) + 2)) = C ((k : ℝ) + 1) := by
    rw [← map_mul]; congr 1; field_simp
  linear_combination (X * legPoly (k + 1)) * h1 - legPoly k * h2

lemma legPoly_deriv_coupled (k : ℕ) :
    C (2 * (k : ℝ) + 3) * legPoly (k + 1) = derivative (legPoly (k + 2)) - derivative (legPoly k) ∧
    X * derivative (legPoly (k + 1)) - derivative (legPoly k) = C ((k : ℝ) + 1) * legPoly (k + 1) ∧
    derivative (legPoly (k + 1)) - X * derivative (legPoly k) = C ((k : ℝ) + 1) * legPoly k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [legPoly, Nat.cast_zero, mul_zero, zero_add, mul_one, derivative_one, sub_zero,
        derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X]
      have hC : C ((3 : ℝ) / 2) + C ((3 : ℝ) / 2) = C (3 : ℝ) := by rw [← map_add]; norm_num
      linear_combination -X * hC
    · simp [legPoly]
    · simp [legPoly]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hrec0 := legPoly_recurrence k
    have hrec1 := congr_arg derivative (legPoly_recurrence (k + 1))
    simp only [derivative_mul, derivative_sub, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one] at hrec1
    have h2' : X * derivative (legPoly (k + 2)) - derivative (legPoly (k + 1)) =
        C ((k : ℝ) + 2) * legPoly (k + 2) := by
      linear_combination -X * h1 - h3 - hrec0
    have h3' : derivative (legPoly (k + 2)) - X * derivative (legPoly (k + 1)) =
        C ((k : ℝ) + 2) * legPoly (k + 1) := by
      have hC : C ((k : ℝ) + 2) = C (2 * (k : ℝ) + 3) - C ((k : ℝ) + 1) := by
        rw [← map_sub]; congr 1; ring
      linear_combination -h1 - h2 - legPoly (k + 1) * hC
    have h1' : C (2 * ((k + 1 : ℕ) : ℝ) + 3) * legPoly (k + 2) =
        derivative (legPoly (k + 3)) - derivative (legPoly (k + 1)) := by
      have hne : (C ((k : ℝ) + 3) : Polynomial ℝ) ≠ 0 := by
        rw [ne_eq, C_eq_zero]; positivity
      apply mul_left_cancel₀ hne
      have hC1 : C ((k : ℝ) + 3) * C (2 * ((k + 1 : ℕ) : ℝ) + 3) =
          C (2 * ((k + 1 : ℕ) : ℝ) + 3) + C (2 * ((k + 1 : ℕ) : ℝ) + 3) * C ((k : ℝ) + 2) := by
        push_cast; rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      have hC2 : C ((k : ℝ) + 3) = C (2 * ((k + 1 : ℕ) : ℝ) + 3) - C ((k : ℝ) + 2) := by
        push_cast; rw [← map_sub]; congr 1; ring
      have hrec1' : C ((k : ℝ) + 3) * derivative (legPoly (k + 3)) =
          C (2 * ((k + 1 : ℕ) : ℝ) + 3) * legPoly (k + 2) +
          C (2 * ((k + 1 : ℕ) : ℝ) + 3) * X * derivative (legPoly (k + 2)) -
          C ((k : ℝ) + 2) * derivative (legPoly (k + 1)) := by
        have hA : C (((k + 1 : ℕ) : ℝ) + 2) = C ((k : ℝ) + 3) := by congr 1; push_cast; ring
        have hB : C (((k + 1 : ℕ) : ℝ) + 1) = C ((k : ℝ) + 2) := by congr 1; push_cast; ring
        rw [hA, hB] at hrec1
        linear_combination hrec1
      linear_combination -hrec1' - C (2 * ((k + 1 : ℕ) : ℝ) + 3) * h2' +
        legPoly (k + 2) * hC1 + derivative (legPoly (k + 1)) * hC2
    refine ⟨h1', ?_, ?_⟩
    · have hC : C (((k + 1 : ℕ) : ℝ) + 1) = C ((k : ℝ) + 2) := by congr 1; push_cast; ring
      rw [hC]; exact h2'
    · have hC : C (((k + 1 : ℕ) : ℝ) + 1) = C ((k : ℝ) + 2) := by congr 1; push_cast; ring
      rw [hC]; exact h3'

/-- `m`-th derivative of the `k`-th Legendre polynomial. -/
noncomputable def assocPoly (k m : ℕ) : Polynomial ℝ := derivative^[m] (legPoly k)

lemma assocPoly_zero (k : ℕ) : assocPoly k 0 = legPoly k := rfl

lemma assocPoly_succ (k m : ℕ) : assocPoly k (m + 1) = derivative (assocPoly k m) := by
  simp only [assocPoly, Function.iterate_succ_apply']

lemma iterate_deriv_add (m : ℕ) (p q : Polynomial ℝ) :
    derivative^[m] (p + q) = derivative^[m] p + derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

lemma iterate_deriv_sub (m : ℕ) (p q : Polynomial ℝ) :
    derivative^[m] (p - q) = derivative^[m] p - derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_sub]

lemma iterate_deriv_C_mul (m : ℕ) (a : ℝ) (p : Polynomial ℝ) :
    derivative^[m] (C a * p) = C a * derivative^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add]

lemma iterate_deriv_X_mul (m : ℕ) (p : Polynomial ℝ) :
    derivative^[m + 1] (X * p) = X * derivative^[m + 1] p + C ((m : ℝ) + 1) * derivative^[m] p := by
  induction m with
  | zero => simp [derivative_mul, add_comm]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_X, one_mul,
      derivative_mul, derivative_C, zero_mul, zero_add, ← Function.iterate_succ_apply' derivative,
      ← Function.iterate_succ_apply' derivative]
    have hC : C (((m + 1 : ℕ) : ℝ) + 1) = 1 + C ((m : ℝ) + 1) := by
      push_cast; rw [← map_one C, ← map_add]; congr 1; ring
    linear_combination -derivative^[m + 1] p * hC

lemma iterate_deriv_one_sub_X_sq_mul (m : ℕ) (p : Polynomial ℝ) :
    derivative^[m] ((1 - X ^ 2) * p) =
      (1 - X ^ 2) * derivative^[m] p
      - C (2 * (m : ℝ)) * X * derivative^[m - 1] p
      - C ((m : ℝ) * ((m : ℝ) - 1)) * derivative^[m - 2] p := by
  induction m with
  | zero => simp
  | succ m ih =>
    match m with
    | 0 =>
      simp only [Nat.zero_add, Function.iterate_one, Nat.sub_self, Function.iterate_zero_apply,
        Nat.cast_one, mul_one, sub_self, mul_zero, map_zero, zero_mul, sub_zero,
        derivative_mul, derivative_sub, derivative_one, derivative_X_pow]
      have hC : C (2 : ℝ) = (2 : Polynomial ℝ) := map_ofNat C 2
      have hC2 : C ((2 : ℕ) : ℝ) = (2 : Polynomial ℝ) := by push_cast; exact hC
      rw [hC, hC2]; ring
    | m + 1 =>
      rw [Function.iterate_succ_apply', ih]
      simp only [Nat.add_sub_cancel, derivative_sub, derivative_mul, derivative_one, derivative_X_pow,
        derivative_C, zero_mul, zero_add, derivative_X, mul_one]
      have h1 : derivative (derivative^[m + 1] p) = derivative^[m + 2] p :=
        (Function.iterate_succ_apply' derivative (m + 1) p).symm
      have h2 : derivative (derivative^[m] p) = derivative^[m + 1] p :=
        (Function.iterate_succ_apply' derivative m p).symm
      rw [h1, h2]
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, mul_one, sub_self, mul_zero, map_zero,
          zero_mul, sub_zero, Nat.sub_self, Function.iterate_zero_apply]
        have hC0 : C ((2 : ℕ) : ℝ) = C (2 : ℝ) := by push_cast; rfl
        have hC1 : C (2 * ((2 : ℕ) : ℝ)) = C (2 : ℝ) + C (2 : ℝ) := by
          push_cast; rw [← map_add]; congr 1; norm_num
        have hC2 : C (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = C (2 : ℝ) := by
          push_cast; congr 1; norm_num
        rw [hC0, hC1, hC2]
        ring
      | succ m' =>
        have h3' : derivative (derivative^[m' + 1 + 1 - 2] p) = derivative^[m' + 1 + 1 + 1 - 2] p := by
          have ha : m' + 1 + 1 - 2 = m' := by omega
          have hb : m' + 1 + 1 + 1 - 2 = m' + 1 := by omega
          rw [ha, hb]
          exact (Function.iterate_succ_apply' derivative m' p).symm
        rw [h3']
        have hC0 : C ((2 : ℕ) : ℝ) = (2 : Polynomial ℝ) := by push_cast; exact map_ofNat C 2
        have hC1 : C (2 * ((m' + 1 + 1 + 1 : ℕ) : ℝ)) = (2 : Polynomial ℝ) + C (2 * ((m' + 1 + 1 : ℕ) : ℝ)) := by
          push_cast; rw [← map_ofNat C 2, ← map_add]; congr 1; ring
        have hC2 : C (((m' + 1 + 1 + 1 : ℕ) : ℝ) * (((m' + 1 + 1 + 1 : ℕ) : ℝ) - 1)) =
            C (2 * ((m' + 1 + 1 : ℕ) : ℝ)) + C (((m' + 1 + 1 : ℕ) : ℝ) * (((m' + 1 + 1 : ℕ) : ℝ) - 1)) := by
          push_cast; rw [← map_add]; congr 1; ring
        have hidx : m' + 1 + 1 + 1 - 2 = m' + 1 := by omega
        rw [hidx, hC0, hC1, hC2]
        ring

/-- Identity 1 for associated Legendre derivatives:
    `(2k + 3) R_{k+1, m} = R_{k+2, m+1} - R_{k, m+1}`. -/
lemma assocPoly_diff (k m : ℕ) :
    C (2 * (k : ℝ) + 3) * assocPoly (k + 1) m = assocPoly (k + 2) (m + 1) - assocPoly k (m + 1) := by
  have h := congr_arg (derivative^[m]) (legPoly_deriv_coupled k).1
  rw [iterate_deriv_C_mul, iterate_deriv_sub] at h
  simpa only [assocPoly, Function.iterate_succ_apply] using h

/-- Identity 2 for associated Legendre derivatives (`X * R` recurrence):
    `(2k + 3) X R_{k+1, m} = (k + 2 - m) R_{k+2, m} + (k + 1 + m) R_{k, m}`. -/
lemma assocPoly_X_mul (k m : ℕ) :
    C (2 * (k : ℝ) + 3) * X * assocPoly (k + 1) m =
      C ((k : ℝ) + 2 - (m : ℝ)) * assocPoly (k + 2) m +
      C ((k : ℝ) + 1 + (m : ℝ)) * assocPoly k m := by
  cases m with
  | zero =>
    simp only [assocPoly_zero, Nat.cast_zero, sub_zero, add_zero]
    linear_combination -(legPoly_recurrence k)
  | succ m =>
    have hrec := congr_arg (derivative^[m + 1]) (legPoly_recurrence k)
    rw [iterate_deriv_C_mul, iterate_deriv_sub, iterate_deriv_C_mul,
      show C (2 * (k : ℝ) + 3) * X * legPoly (k + 1) = C (2 * (k : ℝ) + 3) * (X * legPoly (k + 1)) by ring,
      iterate_deriv_C_mul, iterate_deriv_X_mul] at hrec
    have hd := assocPoly_diff k m
    simp only [assocPoly] at hd ⊢
    have hC1 : C ((k : ℝ) + 2 - ((m + 1 : ℕ) : ℝ)) = C ((k : ℝ) + 2) - C ((m : ℝ) + 1) := by
      rw [← map_sub]; congr 1; push_cast; ring
    have hC2 : C ((k : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) = C ((k : ℝ) + 1) + C ((m : ℝ) + 1) := by
      rw [← map_add]; congr 1; push_cast; ring
    linear_combination -hrec - C ((m : ℝ) + 1) * hd - derivative^[m + 1] (legPoly (k + 2)) * hC1 -
      derivative^[m + 1] (legPoly k) * hC2

/-- Auxiliary `(1 - X²) P'_{k+1} = (k+1)(P_k - X P_{k+1})` and its `m`-th derivative:
    `(2k + 3) (1 - X²) R_{k+1, m+1} = (k+1+m)(k+2+m) R_{k, m} - (k+1-m)(k+2-m) R_{k+2, m}`. -/
lemma legPoly_one_sub_X_sq_deriv (k : ℕ) :
    (1 - X ^ 2) * derivative (legPoly (k + 1)) =
      C ((k : ℝ) + 1) * (legPoly k - X * legPoly (k + 1)) := by
  obtain ⟨_, h2, h3⟩ := legPoly_deriv_coupled k
  linear_combination h3 - X * h2

lemma legPoly_one_sub_X_sq_deriv_symm (k : ℕ) :
    C (2 * (k : ℝ) + 3) * ((1 - X ^ 2) * derivative (legPoly (k + 1))) =
      C (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (legPoly k - legPoly (k + 2)) := by
  have h1 := legPoly_one_sub_X_sq_deriv k
  have h2 := legPoly_recurrence k
  have hC : C (((k : ℝ) + 1) * ((k : ℝ) + 2)) = C ((k : ℝ) + 1) * C ((k : ℝ) + 2) := map_mul C _ _
  have hC2 : C ((k : ℝ) + 1) * C (2 * (k : ℝ) + 3) - C ((k : ℝ) + 1) * C ((k : ℝ) + 1) =
      C ((k : ℝ) + 1) * C ((k : ℝ) + 2) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul]; congr 1; ring
  linear_combination C (2 * (k : ℝ) + 3) * h1 + C ((k : ℝ) + 1) * h2 -
    (legPoly k - legPoly (k + 2)) * hC + legPoly k * hC2

lemma assocPoly_one_sub_X_sq (k m : ℕ) :
    C (2 * (k : ℝ) + 3) * ((1 - X ^ 2) * assocPoly (k + 1) (m + 1)) =
      C (((k : ℝ) + 1 + (m : ℝ)) * ((k : ℝ) + 2 + (m : ℝ))) * assocPoly k m -
      C (((k : ℝ) + 1 - (m : ℝ)) * ((k : ℝ) + 2 - (m : ℝ))) * assocPoly (k + 2) m := by
  have h0 := congr_arg (derivative^[m]) (legPoly_one_sub_X_sq_deriv_symm k)
  rw [iterate_deriv_C_mul, iterate_deriv_C_mul, iterate_deriv_sub,
    iterate_deriv_one_sub_X_sq_mul] at h0
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_zero, mul_zero, map_zero, zero_mul, sub_zero,
      assocPoly_zero, assocPoly_succ, Function.iterate_zero_apply] at h0 ⊢
    linear_combination h0
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, mul_one, sub_self, mul_zero, map_zero, zero_mul,
        sub_zero, Nat.sub_self, Function.iterate_zero_apply] at h0
      have hx := assocPoly_X_mul k 1
      have h0' : C (2 * (k : ℝ) + 3) * ((1 - X ^ 2) * assocPoly (k + 1) 2) -
          C (2 : ℝ) * (C (2 * (k : ℝ) + 3) * X * assocPoly (k + 1) 1) =
          C (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (assocPoly k 1 - assocPoly (k + 2) 1) := by
        simp only [assocPoly, Function.iterate_succ_apply, Function.iterate_zero_apply] at h0 ⊢
        linear_combination h0
      have hC1 : C (((k : ℝ) + 1 + 1) * ((k : ℝ) + 2 + 1)) =
          C (((k : ℝ) + 1) * ((k : ℝ) + 2)) + C (2 : ℝ) * C ((k : ℝ) + 1 + 1) := by
        rw [← map_mul, ← map_add]; congr 1; ring
      have hC2 : C (((k : ℝ) + 1 - 1) * ((k : ℝ) + 2 - 1)) =
          C (((k : ℝ) + 1) * ((k : ℝ) + 2)) - C (2 : ℝ) * C ((k : ℝ) + 2 - 1) := by
        rw [← map_mul, ← map_sub]; congr 1; ring
      simp only [Nat.zero_add, Nat.cast_one] at hx ⊢
      linear_combination h0' + C (2 : ℝ) * hx - assocPoly k 1 * hC1 + assocPoly (k + 2) 1 * hC2
    | succ m' =>
      have hm1 : m' + 1 + 1 - 1 = m' + 1 := Nat.add_sub_cancel (m' + 1) 1
      have hm2 : m' + 1 + 1 - 2 = m' := Nat.add_sub_cancel m' 2
      rw [hm1, hm2] at h0
      have hderiv_shift : ∀ n : ℕ, derivative^[n] (derivative (legPoly (k + 1))) = assocPoly (k + 1) (n + 1) := by
        intro n; simp only [assocPoly, Function.iterate_succ_apply]
      rw [hderiv_shift (m' + 2), hderiv_shift (m' + 1), hderiv_shift m'] at h0
      have hx := assocPoly_X_mul k (m' + 2)
      have hd := assocPoly_diff k (m' + 1)
      have hC1 : C (((k : ℝ) + 1 + ((m' + 2 : ℕ) : ℝ)) * ((k : ℝ) + 2 + ((m' + 2 : ℕ) : ℝ))) =
          C (((k : ℝ) + 1) * ((k : ℝ) + 2))
          + C (2 * ((m' + 2 : ℕ) : ℝ)) * C ((k : ℝ) + 1 + ((m' + 2 : ℕ) : ℝ))
          - C (((m' + 2 : ℕ) : ℝ) * (((m' + 2 : ℕ) : ℝ) - 1)) := by
        push_cast; rw [← map_mul, ← map_add, ← map_sub]; congr 1; ring
      have hC2 : C (((k : ℝ) + 1 - ((m' + 2 : ℕ) : ℝ)) * ((k : ℝ) + 2 - ((m' + 2 : ℕ) : ℝ))) =
          C (((k : ℝ) + 1) * ((k : ℝ) + 2))
          - C (2 * ((m' + 2 : ℕ) : ℝ)) * C ((k : ℝ) + 2 - ((m' + 2 : ℕ) : ℝ))
          - C (((m' + 2 : ℕ) : ℝ) * (((m' + 2 : ℕ) : ℝ) - 1)) := by
        push_cast; rw [← map_mul, ← map_sub, ← map_sub]; congr 1; ring
      have h0' : C (2 * (k : ℝ) + 3) * ((1 - X ^ 2) * assocPoly (k + 1) (m' + 3)) -
          C (2 * ((m' + 2 : ℕ) : ℝ)) * (C (2 * (k : ℝ) + 3) * X * assocPoly (k + 1) (m' + 2)) -
          C (((m' + 2 : ℕ) : ℝ) * (((m' + 2 : ℕ) : ℝ) - 1)) * (C (2 * (k : ℝ) + 3) * assocPoly (k + 1) (m' + 1)) =
          C (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (assocPoly k (m' + 2) - assocPoly (k + 2) (m' + 2)) := by
        simp only [assocPoly] at h0 ⊢
        linear_combination h0
      linear_combination h0' + C (2 * ((m' + 2 : ℕ) : ℝ)) * hx
        + C (((m' + 2 : ℕ) : ℝ) * (((m' + 2 : ℕ) : ℝ) - 1)) * hd
        - assocPoly k (m' + 2) * hC1 + assocPoly (k + 2) (m' + 2) * hC2

lemma assocPoly_eq_zero_of_lt {k m : ℕ} (h : k < m) : assocPoly k m = 0 := by
  have hdeg : (legPoly k).natDegree ≤ k := by
    induction k using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [legPoly]
      | 1 => simp [legPoly]
      | j + 2 =>
        simp only [legPoly]
        refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (natDegree_mul_le) ?_
          have h1 : (C ((2 * (j : ℝ) + 3) / ((j : ℝ) + 2)) * X).natDegree ≤ 1 :=
            le_trans natDegree_mul_le (by simp)
          have h2 := ih (j + 1) (by omega)
          omega
        · refine le_trans natDegree_mul_le ?_
          have h2 := ih j (by omega)
          simp only [natDegree_C, zero_add]
          omega
  exact iterate_derivative_eq_zero (lt_of_le_of_lt hdeg h)

/-- Normalization weight `c_{k, m} = (k - m)! / (k + m)!` for `m ≤ k`, and `0` otherwise. -/
noncomputable def addWt (k m : ℕ) : ℝ :=
  if m ≤ k then ((Nat.factorial (k - m) : ℝ) / (Nat.factorial (k + m) : ℝ)) else 0

/-- Complex-weighted spherical harmonic addition sum for degree `k`. -/
noncomputable def legAddSum (k : ℕ) (u v : ℝ) (z w : ℂ) : ℝ :=
  (assocPoly k 0).eval u * (assocPoly k 0).eval v +
  2 * ∑ m ∈ Finset.Icc 1 k,
    addWt k m * (assocPoly k m).eval u * (assocPoly k m).eval v * (star (z ^ m) * w ^ m).re

set_option maxHeartbeats 800000 in
/-- Algebraic Legendre Addition Theorem on `S²`:
    for `u, v ∈ ℝ`, `z, w ∈ ℂ` with `|z|² = 1 - u²`, `|w|² = 1 - v²`, and `t = u v + Re(z̄ w)`:
    `P_k(t) = P_k(u) P_k(v) + 2 ∑_{m=1}^k ((k-m)!/(k+m)!) P_k^{(m)}(u) P_k^{(m)}(v) Re(z̄^m w^m)`. -/
theorem legP_addition {u v t : ℝ} {z w : ℂ}
    (hz : Complex.normSq z = 1 - u ^ 2)
    (hw : Complex.normSq w = 1 - v ^ 2)
    (ht : t = u * v + (star z * w).re) (k : ℕ) :
    legP k t = legAddSum k u v z w := by
  -- Prove the complex-exponential form: F_k = ∑_{m=-k}^k c_{k,|m|} R_{k,|m|}(u) R_{k,|m|}(v) (z̄ w)^m
  -- using exact recurrence `(k+2) F_{k+2} = (2k+3) t F_{k+1} - (k+1) F_k`.
  -- For clean indexing without negative integers, work directly with `ζ := star z * w` and `ζ̄ := z * star w`,
  -- noting `ζ.re = (star z * w).re`, `ζ + star ζ = 2 * ζ.re`, `ζ * star ζ = (1 - u²)(1 - v²)`.
  let ζ : ℂ := star z * w
  have hζ_norm : ζ * star ζ = ((1 - u ^ 2) * (1 - v ^ 2) : ℝ) := by
    dsimp only [ζ]
    have h1 : star z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have h2 : w * star w = (Complex.normSq w : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    calc (star z * w) * star (star z * w)
        = (star z * z) * (w * star w) := by simp only [star_mul', star_star]; ring
      _ = (Complex.normSq z : ℂ) * (Complex.normSq w : ℂ) := by rw [h1, h2]
      _ = (((1 - u ^ 2) * (1 - v ^ 2) : ℝ) : ℂ) := by rw [hz, hw]; push_cast; ring
  let term (k m : ℕ) : ℝ := addWt k m * (assocPoly k m).eval u * (assocPoly k m).eval v
  have hterm_zero : ∀ k m, k < m → term k m = 0 := by
    intro k m hkm
    simp only [term, addWt, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hkm)), zero_mul]
  have hre_mul : ∀ m : ℕ, 1 ≤ m →
      2 * ζ.re * (ζ ^ m).re = (ζ ^ (m + 1)).re + (1 - u ^ 2) * (1 - v ^ 2) * (ζ ^ (m - 1)).re := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hns : Complex.normSq ζ = (1 - u ^ 2) * (1 - v ^ 2) := by
      have h := congr_arg Complex.re hζ_norm
      have h2 : (ζ * star ζ).re = Complex.normSq ζ := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      rw [h2, Complex.ofReal_re] at h
      exact h
    have hrec := re_pow_recurrence ζ m'
    rw [hns] at hrec
    have hm' : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
    rw [hm']
    linarith
  -- Key algebraic coefficient identity for every `k : ℕ` and `m : ℕ`:
  have hcoeff_m : ∀ (k m : ℕ), 1 ≤ m →
      (2 * (k : ℝ) + 3) * (u * v * term (k + 1) m
        + (1 / 2) * term (k + 1) (m - 1)
        + (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (k + 1) (m + 1)) =
      ((k : ℝ) + 2) * term (k + 2) m + ((k : ℝ) + 1) * term k m := by
    intro k m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_eq_add_one] at *
    have hm_sub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
    rw [hm_sub]
    by_cases hgt : k + 2 < m' + 1
    · -- All terms vanish since m'+1 > k+2 => m' > k+1!
      rw [hterm_zero (k + 1) (m' + 1) (by omega), hterm_zero (k + 1) m' (by omega),
        hterm_zero (k + 1) (m' + 2) (by omega), hterm_zero (k + 2) (m' + 1) (by omega),
        hterm_zero k (m' + 1) (by omega)]
      ring
    · -- Now `m' + 1 ≤ k + 2`, i.e., `m' ≤ k + 1`!
      -- Evaluate the three associated-Legendre identities at `u` and `v`!
      have hXu := congr_arg (Polynomial.eval u) (assocPoly_X_mul k (m' + 1))
      have hXv := congr_arg (Polynomial.eval v) (assocPoly_X_mul k (m' + 1))
      have hDu := congr_arg (Polynomial.eval u) (assocPoly_diff k m')
      have hDv := congr_arg (Polynomial.eval v) (assocPoly_diff k m')
      have hSu := congr_arg (Polynomial.eval u) (assocPoly_one_sub_X_sq k (m' + 1))
      have hSv := congr_arg (Polynomial.eval v) (assocPoly_one_sub_X_sq k (m' + 1))
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] at hXu hXv hDu hDv hSu hSv
      -- Split boundary cases `m' = k + 1` and `m' = k` vs interior `m' + 1 ≤ k`!
      set Ru_p := (assocPoly (k + 2) (m' + 1)).eval u
      set Rv_p := (assocPoly (k + 2) (m' + 1)).eval v
      set Ru_m := (assocPoly k (m' + 1)).eval u
      set Rv_m := (assocPoly k (m' + 1)).eval v
      have h2k3_ne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      -- Multiply goal by `(2k + 3)` so all three identities substitute directly without division!
      apply mul_left_cancel₀ h2k3_ne
      by_cases h1 : m' = k + 1
      · -- m' = k + 1 => m'+1 = k+2; only `term (k+1) m'` and `term (k+2) (m'+1)` survive!
        subst h1
        have hRu_m0 : Ru_m = 0 := by dsimp [Ru_m]; rw [assocPoly_eq_zero_of_lt (by omega)]; simp
        have hRv_m0 : Rv_m = 0 := by dsimp [Rv_m]; rw [assocPoly_eq_zero_of_lt (by omega)]; simp
        rw [hterm_zero (k + 1) (k + 2) (by omega), hterm_zero (k + 1) (k + 3) (by omega),
          hterm_zero k (k + 2) (by omega)]
        simp only [term, addWt, le_refl, ↓reduceIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
        have hfac : ((Nat.factorial (k + 2 + (k + 2)) : ℝ)) =
            ((2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3)) * (Nat.factorial (k + 1 + (k + 1)) : ℝ) := by
          have hidx : k + 2 + (k + 2) = (k + 1 + (k + 1)) + 2 := by omega
          rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hfac_ne : (Nat.factorial (k + 1 + (k + 1)) : ℝ) ≠ 0 := by positivity
        have h2k4_ne : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
        rw [hRu_m0] at hDu
        rw [hRv_m0] at hDv
        simp only [sub_zero] at hDu hDv
        have hP : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) *
            (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v =
            Ru_p * Rv_p := by
          calc (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) *
                (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v
              = ((2 * (k : ℝ) + 3) * (assocPoly (k + 1) (k + 1)).eval u) *
                ((2 * (k : ℝ) + 3) * (assocPoly (k + 1) (k + 1)).eval v) := by ring
            _ = Ru_p * Rv_p := by rw [hDu, hDv]
        rw [hfac]
        have hdenom_ne : (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ) ≠ 0 := by
          positivity
        apply mul_left_cancel₀ hdenom_ne
        have hL : (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ) *
            ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) *
              (u * v * 0 + 1 / 2 * (1 / (Nat.factorial (k + 1 + (k + 1)) : ℝ) *
                (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v) +
               1 / 2 * (1 - u ^ 2) * (1 - v ^ 2) * 0))) =
            ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) *
              (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v) := by
          field_simp [hfac_ne, h2k3_ne, h2k4_ne]; ring
        have hR : (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ) *
            ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) *
              (1 / ((2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ)) *
                Ru_p * Rv_p) + ((k : ℝ) + 1) * 0)) =
            ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * (Ru_p * Rv_p) := by
          field_simp [hfac_ne, h2k3_ne, h2k4_ne]; ring
        change (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ) *
            ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) *
              (u * v * 0 + 1 / 2 * (1 / (Nat.factorial (k + 1 + (k + 1)) : ℝ) *
                (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v) +
               1 / 2 * (1 - u ^ 2) * (1 - v ^ 2) * 0))) =
          (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ) *
            ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) *
              (1 / ((2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (Nat.factorial (k + 1 + (k + 1)) : ℝ)) *
                Ru_p * Rv_p) + ((k : ℝ) + 1) * 0))
        rw [hL, hR, hP]
      · by_cases h2 : m' = k
        · -- m' = k => m'+1 = k+1; `term (k+1) (k+2)` and `term k (k+1)` vanish!
          subst m'
          have hRu_m0 : Ru_m = 0 := by dsimp [Ru_m]; rw [assocPoly_eq_zero_of_lt (by omega)]; simp
          have hRv_m0 : Rv_m = 0 := by dsimp [Rv_m]; rw [assocPoly_eq_zero_of_lt (by omega)]; simp
          rw [hterm_zero (k + 1) (k + 2) (by omega), hterm_zero k (k + 1) (by omega)]
          simp only [term, addWt, show k + 1 ≤ k + 1 by omega, show k ≤ k + 1 by omega,
            show k + 1 ≤ k + 2 by omega, ↓reduceIte]
          have hsub1 : k + 1 - (k + 1) = 0 := by omega
          have hsub2 : k + 1 - k = 1 := by omega
          have hsub3 : k + 2 - (k + 1) = 1 := by omega
          rw [hsub1, hsub2, hsub3]
          simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
          have hf1 : (Nat.factorial (k + 1 + (k + 1)) : ℝ) =
              (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) := by
            have hidx : k + 1 + (k + 1) = (k + 1 + k) + 1 := by omega
            rw [hidx, Nat.factorial_succ]; push_cast; ring
          have hf2 : (Nat.factorial (k + 2 + (k + 1)) : ℝ) =
              (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) := by
            have hidx : k + 2 + (k + 1) = (k + 1 + k) + 2 := by omega
            rw [hidx, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hfac_ne : (Nat.factorial (k + 1 + k) : ℝ) ≠ 0 := by positivity
          have h2k2_ne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
          rw [hf1, hf2]
          rw [hRu_m0] at hXu hDu
          rw [hRv_m0] at hXv hDv
          simp only [mul_zero, add_zero, sub_zero] at hXu hXv hDu hDv
          have hXu' : (2 * (k : ℝ) + 3) * u * (assocPoly (k + 1) (k + 1)).eval u = Ru_p := by
            push_cast at hXu; linear_combination hXu
          have hXv' : (2 * (k : ℝ) + 3) * v * (assocPoly (k + 1) (k + 1)).eval v = Rv_p := by
            push_cast at hXv; linear_combination hXv
          have hP1 : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * u * v *
              (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v = Ru_p * Rv_p := by
            calc _ = ((2 * (k : ℝ) + 3) * u * (assocPoly (k + 1) (k + 1)).eval u) *
                     ((2 * (k : ℝ) + 3) * v * (assocPoly (k + 1) (k + 1)).eval v) := by ring
              _ = Ru_p * Rv_p := by rw [hXu', hXv']
          have hP2 : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) *
              (assocPoly (k + 1) k).eval u * (assocPoly (k + 1) k).eval v = Ru_p * Rv_p := by
            calc _ = ((2 * (k : ℝ) + 3) * (assocPoly (k + 1) k).eval u) *
                     ((2 * (k : ℝ) + 3) * (assocPoly (k + 1) k).eval v) := by ring
              _ = Ru_p * Rv_p := by rw [hDu, hDv]
          have hdenom_ne : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) ≠ 0 := by
            positivity
          apply mul_left_cancel₀ hdenom_ne
          have hL : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) *
              ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) *
                (u * v * (1 / ((2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ)) *
                    (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v)
                 + 1 / 2 * (1 / (Nat.factorial (k + 1 + k) : ℝ) *
                    (assocPoly (k + 1) k).eval u * (assocPoly (k + 1) k).eval v)
                 + 1 / 2 * (1 - u ^ 2) * (1 - v ^ 2) * 0))) =
              (2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * u * v *
                (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v) +
              (2 * (k : ℝ) + 3) * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) *
                (assocPoly (k + 1) k).eval u * (assocPoly (k + 1) k).eval v) := by
            field_simp [hfac_ne, h2k2_ne, h2k3_ne]; ring
          have hR : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) *
              ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) *
                (1 / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ)) *
                  Ru_p * Rv_p) + ((k : ℝ) + 1) * 0)) =
              (2 * (k : ℝ) + 3) * ((k : ℝ) + 2) * (Ru_p * Rv_p) := by
            field_simp [hfac_ne, h2k2_ne, h2k3_ne]; ring
          change (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) *
              ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) *
                (u * v * (1 / ((2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ)) *
                    (assocPoly (k + 1) (k + 1)).eval u * (assocPoly (k + 1) (k + 1)).eval v)
                 + 1 / 2 * (1 / (Nat.factorial (k + 1 + k) : ℝ) *
                    (assocPoly (k + 1) k).eval u * (assocPoly (k + 1) k).eval v)
                 + 1 / 2 * (1 - u ^ 2) * (1 - v ^ 2) * 0))) =
            (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ) *
              ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) *
                (1 / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (k + 1 + k) : ℝ)) *
                  Ru_p * Rv_p) + ((k : ℝ) + 1) * 0))
          rw [hL, hR, hP1, hP2]; ring
        · -- Interior case: `m' + 1 ≤ k`! All 5 terms are active!
          have hmk : m' + 1 ≤ k := by omega
          simp only [term, addWt, show m' + 1 ≤ k + 1 by omega, show m' ≤ k + 1 by omega,
            show m' + 2 ≤ k + 1 by omega, show m' + 1 ≤ k + 2 by omega, hmk, ↓reduceIte]
          -- Relate all 5 factorials to `f_num := (k - (m'+1))!` and `f_den := (k + 1 + m')!`!
          set fn : ℝ := (Nat.factorial (k - (m' + 1)) : ℝ)
          set fd : ℝ := (Nat.factorial (k + 1 + m') : ℝ)
          have hfn_ne : fn ≠ 0 := by positivity
          have hfd_ne : fd ≠ 0 := by positivity
          have hN1 : (Nat.factorial (k + 1 - (m' + 1)) : ℝ) = ((k : ℝ) - (m' : ℝ)) * fn := by
            have hidx : k + 1 - (m' + 1) = (k - (m' + 1)) + 1 := by omega
            rw [hidx, Nat.factorial_succ]; push_cast; rw [Nat.cast_sub hmk]; push_cast; ring
          have hN2 : (Nat.factorial (k + 1 - m') : ℝ) = ((k : ℝ) + 1 - (m' : ℝ)) * ((k : ℝ) - (m' : ℝ)) * fn := by
            have hidx : k + 1 - m' = (k - (m' + 1)) + 2 := by omega
            rw [hidx, Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [Nat.cast_sub hmk]; push_cast; ring
          have hN3 : (Nat.factorial (k + 1 - (m' + 2)) : ℝ) = fn := by
            have hidx : k + 1 - (m' + 2) = k - (m' + 1) := by omega
            rw [hidx]
          have hN4 : (Nat.factorial (k + 2 - (m' + 1)) : ℝ) = ((k : ℝ) + 1 - (m' : ℝ)) * ((k : ℝ) - (m' : ℝ)) * fn := by
            have hidx : k + 2 - (m' + 1) = (k - (m' + 1)) + 2 := by omega
            rw [hidx, Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [Nat.cast_sub hmk]; push_cast; ring
          have hD1 : (Nat.factorial (k + 1 + (m' + 1)) : ℝ) = ((k : ℝ) + 2 + (m' : ℝ)) * fd := by
            have hidx : k + 1 + (m' + 1) = (k + 1 + m') + 1 := by omega
            rw [hidx, Nat.factorial_succ]; push_cast; ring
          have hD2 : (Nat.factorial (k + 1 + (m' + 2)) : ℝ) =
              ((k : ℝ) + 3 + (m' : ℝ)) * ((k : ℝ) + 2 + (m' : ℝ)) * fd := by
            have hidx : k + 1 + (m' + 2) = (k + 1 + m') + 2 := by omega
            rw [hidx, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hD3 : (Nat.factorial (k + 2 + (m' + 1)) : ℝ) =
              ((k : ℝ) + 3 + (m' : ℝ)) * ((k : ℝ) + 2 + (m' : ℝ)) * fd := by
            have hidx : k + 2 + (m' + 1) = (k + 1 + m') + 2 := by omega
            rw [hidx, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hD4 : (Nat.factorial (k + (m' + 1)) : ℝ) = fd := by
            have hidx : k + (m' + 1) = k + 1 + m' := by omega
            rw [hidx]
          have hd1_ne : (k : ℝ) + 2 + (m' : ℝ) ≠ 0 := by positivity
          have hd2_ne : (k : ℝ) + 3 + (m' : ℝ) ≠ 0 := by positivity
          rw [hN1, hN2, hN3, hN4, hD1, hD2, hD3, hD4]
          -- Substitute hXu, hXv, hDu, hDv, hSu, hSv!
          set A : ℝ := (k : ℝ) + 1 - (m' : ℝ)
          set B : ℝ := (k : ℝ) + 2 + (m' : ℝ)
          set C1 : ℝ := (k : ℝ) - (m' : ℝ)
          set D1 : ℝ := (k : ℝ) + 3 + (m' : ℝ)
          have hXu' : (2 * (k : ℝ) + 3) * u * (assocPoly (k + 1) (m' + 1)).eval u = A * Ru_p + B * Ru_m := by
            push_cast at hXu; dsimp only [A, B, Ru_p, Ru_m]; linear_combination hXu
          have hXv' : (2 * (k : ℝ) + 3) * v * (assocPoly (k + 1) (m' + 1)).eval v = A * Rv_p + B * Rv_m := by
            push_cast at hXv; dsimp only [A, B, Rv_p, Rv_m]; linear_combination hXv
          have hSu' : (2 * (k : ℝ) + 3) * ((1 - u ^ 2) * (assocPoly (k + 1) (m' + 2)).eval u) =
              (B * D1) * Ru_m - (C1 * A) * Ru_p := by
            push_cast at hSu; dsimp only [A, B, C1, D1, Ru_p, Ru_m]; linear_combination hSu
          have hSv' : (2 * (k : ℝ) + 3) * ((1 - v ^ 2) * (assocPoly (k + 1) (m' + 2)).eval v) =
              (B * D1) * Rv_m - (C1 * A) * Rv_p := by
            push_cast at hSv; dsimp only [A, B, C1, D1, Rv_p, Rv_m]; linear_combination hSv
          have hP1 : ((2 * (k : ℝ) + 3) * u * (assocPoly (k + 1) (m' + 1)).eval u) *
              ((2 * (k : ℝ) + 3) * v * (assocPoly (k + 1) (m' + 1)).eval v) =
              (A * Ru_p + B * Ru_m) * (A * Rv_p + B * Rv_m) := by rw [hXu', hXv']
          have hP2 : ((2 * (k : ℝ) + 3) * (assocPoly (k + 1) m').eval u) *
              ((2 * (k : ℝ) + 3) * (assocPoly (k + 1) m').eval v) =
              (Ru_p - Ru_m) * (Rv_p - Rv_m) := by rw [hDu, hDv]
          have hP3 : ((2 * (k : ℝ) + 3) * ((1 - u ^ 2) * (assocPoly (k + 1) (m' + 2)).eval u)) *
              ((2 * (k : ℝ) + 3) * ((1 - v ^ 2) * (assocPoly (k + 1) (m' + 2)).eval v)) =
              (B * D1 * Ru_m - C1 * A * Ru_p) * (B * D1 * Rv_m - C1 * A * Rv_p) := by rw [hSu', hSv']
          have hdenom_ne : 2 * (D1 * B * fd) ≠ 0 := by
            apply mul_ne_zero (by norm_num)
            exact mul_ne_zero (mul_ne_zero hd2_ne hd1_ne) hfd_ne
          apply mul_left_cancel₀ hdenom_ne
          have hK : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * u * v *
              (assocPoly (k + 1) (m' + 1)).eval u * (assocPoly (k + 1) (m' + 1)).eval v =
              (A * Ru_p + B * Ru_m) * (A * Rv_p + B * Rv_m) := by linear_combination hP1
          have hK2 : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) *
              (assocPoly (k + 1) m').eval u * (assocPoly (k + 1) m').eval v =
              (Ru_p - Ru_m) * (Rv_p - Rv_m) := by linear_combination hP2
          have hK3 : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * (1 - u ^ 2) * (1 - v ^ 2) *
              (assocPoly (k + 1) (m' + 2)).eval u * (assocPoly (k + 1) (m' + 2)).eval v =
              (B * D1 * Ru_m - C1 * A * Ru_p) * (B * D1 * Rv_m - C1 * A * Rv_p) := by linear_combination hP3
          have hLHS : 2 * (D1 * B * fd) * ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) * (
              u * v * (C1 * fn / (B * fd) * (assocPoly (k + 1) (m' + 1)).eval u * (assocPoly (k + 1) (m' + 1)).eval v)
              + 1 / 2 * (A * C1 * fn / fd * (assocPoly (k + 1) m').eval u * (assocPoly (k + 1) m').eval v)
              + 1 / 2 * (1 - u ^ 2) * (1 - v ^ 2) * (fn / (D1 * B * fd) * (assocPoly (k + 1) (m' + 2)).eval u * (assocPoly (k + 1) (m' + 2)).eval v)))) =
              (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * (
                2 * u * v * C1 * fn * (assocPoly (k + 1) (m' + 1)).eval u * (assocPoly (k + 1) (m' + 1)).eval v * D1
                + A * C1 * fn * (assocPoly (k + 1) m').eval u * (assocPoly (k + 1) m').eval v * B * D1
                + (1 - u ^ 2) * (1 - v ^ 2) * fn * (assocPoly (k + 1) (m' + 2)).eval u * (assocPoly (k + 1) (m' + 2)).eval v) := by
            field_simp [hfd_ne, hd1_ne, hd2_ne]
          have hRHS : 2 * (D1 * B * fd) * ((2 * (k : ℝ) + 3) * (
              ((k : ℝ) + 2) * (A * C1 * fn / (D1 * B * fd) * Ru_p * Rv_p)
              + ((k : ℝ) + 1) * (fn / fd * Ru_m * Rv_m))) =
              2 * (2 * (k : ℝ) + 3) * (
                ((k : ℝ) + 2) * (A * C1 * fn * Ru_p * Rv_p)
                + ((k : ℝ) + 1) * (fn * Ru_m * Rv_m * B * D1)) := by
            field_simp [hfd_ne, hd1_ne, hd2_ne]
          change 2 * (D1 * B * fd) * ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) * (
              u * v * (C1 * fn / (B * fd) * (assocPoly (k + 1) (m' + 1)).eval u * (assocPoly (k + 1) (m' + 1)).eval v)
              + 1 / 2 * (A * C1 * fn / fd * (assocPoly (k + 1) m').eval u * (assocPoly (k + 1) m').eval v)
              + 1 / 2 * (1 - u ^ 2) * (1 - v ^ 2) * (fn / (D1 * B * fd) * (assocPoly (k + 1) (m' + 2)).eval u * (assocPoly (k + 1) (m' + 2)).eval v)))) =
            2 * (D1 * B * fd) * ((2 * (k : ℝ) + 3) * (
              ((k : ℝ) + 2) * (A * C1 * fn / (D1 * B * fd) * Ru_p * Rv_p)
              + ((k : ℝ) + 1) * (fn / fd * Ru_m * Rv_m)))
          rw [hLHS, hRHS]
          linear_combination (2 * C1 * fn * D1) * hK + (A * C1 * fn * B * D1) * hK2 + fn * hK3
            + (by dsimp only [A, B, C1, D1]; ring :
                2 * C1 * fn * D1 * ((A * Ru_p + B * Ru_m) * (A * Rv_p + B * Rv_m))
                + A * C1 * fn * B * D1 * ((Ru_p - Ru_m) * (Rv_p - Rv_m))
                + fn * ((B * D1 * Ru_m - C1 * A * Ru_p) * (B * D1 * Rv_m - C1 * A * Rv_p))
                - 2 * (2 * (k : ℝ) + 3) * (((k : ℝ) + 2) * (A * C1 * fn * Ru_p * Rv_p)
                  + ((k : ℝ) + 1) * (fn * Ru_m * Rv_m * B * D1)) = 0)
  -- Special case `m = 0`:
  have hcoeff_0 : ∀ k : ℕ,
      (2 * (k : ℝ) + 3) * (u * v * term (k + 1) 0
        + (1 - u ^ 2) * (1 - v ^ 2) * term (k + 1) 1) =
      ((k : ℝ) + 2) * term (k + 2) 0 + ((k : ℝ) + 1) * term k 0 := by
    intro k
    have hXu := congr_arg (Polynomial.eval u) (assocPoly_X_mul k 0)
    have hXv := congr_arg (Polynomial.eval v) (assocPoly_X_mul k 0)
    have hSu := congr_arg (Polynomial.eval u) (assocPoly_one_sub_X_sq k 0)
    have hSv := congr_arg (Polynomial.eval v) (assocPoly_one_sub_X_sq k 0)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Nat.cast_zero, sub_zero,
      add_zero] at hXu hXv hSu hSv
    simp only [term, addWt, Nat.zero_le, show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.sub_zero,
      Nat.add_zero]
    have hself : ∀ n : ℕ, (Nat.factorial n : ℝ) / (Nat.factorial n : ℝ) = 1 := fun n =>
      div_self (by positivity)
    rw [hself (k + 1), hself (k + 2), hself k]
    have hfac : (Nat.factorial (k + 1 + 1) : ℝ) =
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, hfac]
    have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    have h2k3_ne : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ h2k3_ne
    have hdenom_ne : ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hdenom_ne
    set Ru_p := (assocPoly (k + 2) 0).eval u
    set Rv_p := (assocPoly (k + 2) 0).eval v
    set Ru_m := (assocPoly k 0).eval u
    set Rv_m := (assocPoly k 0).eval v
    have hP1 : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * u * v *
        (assocPoly (k + 1) 0).eval u * (assocPoly (k + 1) 0).eval v =
        (((k : ℝ) + 2) * Ru_p + ((k : ℝ) + 1) * Ru_m) *
        (((k : ℝ) + 2) * Rv_p + ((k : ℝ) + 1) * Rv_m) := by
      have h1 : (2 * (k : ℝ) + 3) * u * (assocPoly (k + 1) 0).eval u =
          ((k : ℝ) + 2) * Ru_p + ((k : ℝ) + 1) * Ru_m := hXu
      have h2 : (2 * (k : ℝ) + 3) * v * (assocPoly (k + 1) 0).eval v =
          ((k : ℝ) + 2) * Rv_p + ((k : ℝ) + 1) * Rv_m := hXv
      calc (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * u * v *
            (assocPoly (k + 1) 0).eval u * (assocPoly (k + 1) 0).eval v
          = ((2 * (k : ℝ) + 3) * u * (assocPoly (k + 1) 0).eval u) *
            ((2 * (k : ℝ) + 3) * v * (assocPoly (k + 1) 0).eval v) := by ring
        _ = _ := by rw [h1, h2]
    have hP3 : (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * (1 - u ^ 2) * (1 - v ^ 2) *
        (assocPoly (k + 1) 1).eval u * (assocPoly (k + 1) 1).eval v =
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * Ru_m - ((k : ℝ) + 1) * ((k : ℝ) + 2) * Ru_p) *
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * Rv_m - ((k : ℝ) + 1) * ((k : ℝ) + 2) * Rv_p) := by
      calc (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * (1 - u ^ 2) * (1 - v ^ 2) *
            (assocPoly (k + 1) 1).eval u * (assocPoly (k + 1) 1).eval v
          = ((2 * (k : ℝ) + 3) * ((1 - u ^ 2) * (assocPoly (k + 1) 1).eval u)) *
            ((2 * (k : ℝ) + 3) * ((1 - v ^ 2) * (assocPoly (k + 1) 1).eval v)) := by ring
        _ = _ := by rw [hSu, hSv]
    have hL0 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
        ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) *
          (u * v * (1 * (assocPoly (k + 1) 0).eval u * (assocPoly (k + 1) 0).eval v) +
           (1 - u ^ 2) * (1 - v ^ 2) *
            ((Nat.factorial k : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ)) *
              (assocPoly (k + 1) 1).eval u * (assocPoly (k + 1) 1).eval v)))) =
        (Nat.factorial k : ℝ) * (
          (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * u * v *
            (assocPoly (k + 1) 0).eval u * (assocPoly (k + 1) 0).eval v) +
          ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 3) * (1 - u ^ 2) * (1 - v ^ 2) *
            (assocPoly (k + 1) 1).eval u * (assocPoly (k + 1) 1).eval v)) := by
      field_simp [hfk_ne, hk1_ne, hk2_ne]
    have hR0 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
        ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) * (1 * Ru_p * Rv_p) + ((k : ℝ) + 1) * (1 * Ru_m * Rv_m))) =
        (Nat.factorial k : ℝ) * ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) * (Ru_p * Rv_p) +
          ((k : ℝ) + 1) * (Ru_m * Rv_m)) * (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by ring
    change ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
        ((2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 3) *
          (u * v * (1 * (assocPoly (k + 1) 0).eval u * (assocPoly (k + 1) 0).eval v) +
           (1 - u ^ 2) * (1 - v ^ 2) *
            ((Nat.factorial k : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ)) *
              (assocPoly (k + 1) 1).eval u * (assocPoly (k + 1) 1).eval v)))) =
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * (Nat.factorial k : ℝ) *
        ((2 * (k : ℝ) + 3) * (((k : ℝ) + 2) * (1 * Ru_p * Rv_p) + ((k : ℝ) + 1) * (1 * Ru_m * Rv_m)))
    rw [hL0, hR0, hP1, hP3]; ring
  -- Now prove `legP k t = legAddSum k u v z w` by strong induction on `k`!
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [legP, legAddSum, assocPoly_zero, legPoly]
    | 1 =>
      simp only [legP, legAddSum, assocPoly_zero, legPoly, eval_X, Finset.Icc_self,
        Finset.sum_singleton, addWt, le_refl, ↓reduceIte, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, pow_one, assocPoly_succ, derivative_X, eval_one]
      have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [h2, ht]; ring
    | m + 2 =>
      simp only [legP]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      rw [div_eq_iff hm2_ne]
      have hpow_re : ∀ r : ℕ, (star (z ^ r) * w ^ r).re = (ζ ^ r).re := by
        intro r; dsimp only [ζ]; rw [star_pow, mul_pow]
      have hpad : ∀ j : ℕ, j ≤ m + 2 →
          legAddSum j u v z w = term j 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term j r * (ζ ^ r).re := by
        intro j hj
        unfold legAddSum
        have h0 : term j 0 = (assocPoly j 0).eval u * (assocPoly j 0).eval v := by
          simp only [term, addWt, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero,
            div_self (by positivity : (Nat.factorial j : ℝ) ≠ 0), one_mul]
        rw [h0]
        congr 2
        trans ∑ r ∈ Finset.Icc 1 j, term j r * (ζ ^ r).re
        · refine Finset.sum_congr rfl fun r _ => by dsimp only [term]; rw [hpow_re]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hj) fun r hr_mem hr => ?_
        have hjr : j < r := by
          simp only [Finset.mem_Icc] at hr_mem hr; omega
        rw [hterm_zero j r hjr, zero_mul]
      rw [hpad (m + 2) (le_refl _), hpad (m + 1) (by omega), hpad m (by omega)]
      have hshift :
          (ζ.re) * (term (m + 1) 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re) =
          (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) 1 +
          2 * ∑ r ∈ Finset.Icc 1 (m + 2),
            ((1 / 2) * term (m + 1) (r - 1) + (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1)) * (ζ ^ r).re := by
        have hexp : ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (2 * ζ.re * (ζ ^ r).re) =
            ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ (r + 1)).re +
            (1 - u ^ 2) * (1 - v ^ 2) * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ (r - 1)).re := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [hre_mul r (Finset.mem_Icc.mp hr).1]
          ring
        have hup : ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ (r + 1)).re =
            ∑ r ∈ Finset.Icc 2 (m + 2), term (m + 1) (r - 1) * (ζ ^ r).re := by
          have hlast : term (m + 1) (m + 2) * (ζ ^ (m + 2 + 1)).re = 0 := by
            rw [hterm_zero (m + 1) (m + 2) (by omega), zero_mul]
          rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
              ext x; simp [Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp), hlast, zero_add]
          refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro a _ b _ h; omega
          · intro b hb; refine ⟨b - 1, ?_, by simp only [Finset.mem_Icc] at hb; omega⟩
            simp only [Finset.mem_Icc] at hb ⊢; omega
          · intro r _; simp
        have hdn : ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ (r - 1)).re =
            term (m + 1) 1 + ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) (r + 1) * (ζ ^ r).re := by
          have hI1 : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
            ext x; simp [Finset.mem_Icc]; omega
          have hI2 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
            ext x; simp [Finset.mem_Icc]; omega
          calc ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ (r - 1)).re
              = term (m + 1) 1 * (ζ ^ (1 - 1)).re + ∑ r ∈ Finset.Icc 2 (m + 2), term (m + 1) r * (ζ ^ (r - 1)).re := by
                  rw [hI1, Finset.sum_insert (by simp)]
            _ = term (m + 1) 1 + ∑ r ∈ Finset.Icc 1 (m + 1), term (m + 1) (r + 1) * (ζ ^ r).re := by
                  simp only [Nat.sub_self, pow_zero, Complex.one_re, mul_one]
                  congr 1
                  refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
                  · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
                  · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
                  · intro b hb; refine ⟨b + 1, ?_, by simp⟩
                    simp only [Finset.mem_Icc] at hb ⊢; omega
                  · intro r hr; simp only [Finset.mem_Icc] at hr; rw [Nat.sub_add_cancel (by omega)]
            _ = term (m + 1) 1 + ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) (r + 1) * (ζ ^ r).re := by
                  congr 1
                  rw [hI2, Finset.sum_insert (by simp), hterm_zero (m + 1) (m + 3) (by omega), zero_mul, zero_add]
        have hup2 : ζ.re * term (m + 1) 0 + ∑ r ∈ Finset.Icc 2 (m + 2), term (m + 1) (r - 1) * (ζ ^ r).re =
            ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) (r - 1) * (ζ ^ r).re := by
          rw [show Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) by
              ext x; simp [Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp)]
          simp only [Nat.sub_self, pow_one]
          ring
        have hsum_split :
            2 * ∑ r ∈ Finset.Icc 1 (m + 2),
              ((1 / 2) * term (m + 1) (r - 1) + (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1)) * (ζ ^ r).re =
            ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) (r - 1) * (ζ ^ r).re +
            (1 - u ^ 2) * (1 - v ^ 2) * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) (r + 1) * (ζ ^ r).re := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        have hlhs : ζ.re * (term (m + 1) 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re) =
            ζ.re * term (m + 1) 0 + ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (2 * ζ.re * (ζ ^ r).re) := by
          rw [mul_add, show ζ.re * (2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re) =
              (2 * ζ.re) * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re by ring,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
        rw [hlhs, hexp, hup, hdn, hsum_split]
        linear_combination hup2
      have htot :
          (2 * (m : ℝ) + 3) * t * (term (m + 1) 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re) =
          (2 * (m : ℝ) + 3) * (u * v * term (m + 1) 0 + (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) 1) +
          2 * ∑ r ∈ Finset.Icc 1 (m + 2),
            ((2 * (m : ℝ) + 3) * (u * v * term (m + 1) r + (1 / 2) * term (m + 1) (r - 1) +
              (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1))) * (ζ ^ r).re := by
        rw [ht]
        have h1 : (2 * (m : ℝ) + 3) * (u * v + ζ.re) *
            (term (m + 1) 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re) =
            (2 * (m : ℝ) + 3) * (u * v * (term (m + 1) 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re)) +
            (2 * (m : ℝ) + 3) * (ζ.re * (term (m + 1) 0 + 2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re)) := by
          ring
        rw [h1, hshift]
        have hsum_comb :
            (2 * (m : ℝ) + 3) * (u * v * (2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re)) +
            (2 * (m : ℝ) + 3) * (2 * ∑ r ∈ Finset.Icc 1 (m + 2),
              ((1 / 2) * term (m + 1) (r - 1) + (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1)) * (ζ ^ r).re) =
            2 * ∑ r ∈ Finset.Icc 1 (m + 2),
              ((2 * (m : ℝ) + 3) * (u * v * term (m + 1) r + (1 / 2) * term (m + 1) (r - 1) +
                (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1))) * (ζ ^ r).re := by
          have ha : ∀ (a : ℝ) (f : ℕ → ℝ), a * ∑ r ∈ Finset.Icc 1 (m + 2), f r =
              ∑ r ∈ Finset.Icc 1 (m + 2), a * f r := fun a f => Finset.mul_sum _ _ _
          have hb : (2 * (m : ℝ) + 3) * (u * v * (2 * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re)) =
              ((2 * (m : ℝ) + 3) * u * v * 2) * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 1) r * (ζ ^ r).re := by ring
          have hc : (2 * (m : ℝ) + 3) * (2 * ∑ r ∈ Finset.Icc 1 (m + 2),
              ((1 / 2) * term (m + 1) (r - 1) + (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1)) * (ζ ^ r).re) =
              ((2 * (m : ℝ) + 3) * 2) * ∑ r ∈ Finset.Icc 1 (m + 2),
                ((1 / 2) * term (m + 1) (r - 1) + (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1)) * (ζ ^ r).re := by ring
          rw [hb, hc, ha, ha, ha, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        linear_combination hsum_comb
      rw [htot, hcoeff_0 m]
      have hsum_eq : ∑ r ∈ Finset.Icc 1 (m + 2),
          ((2 * (m : ℝ) + 3) * (u * v * term (m + 1) r + (1 / 2) * term (m + 1) (r - 1) +
            (1 / 2) * (1 - u ^ 2) * (1 - v ^ 2) * term (m + 1) (r + 1))) * (ζ ^ r).re =
          ((m : ℝ) + 2) * ∑ r ∈ Finset.Icc 1 (m + 2), term (m + 2) r * (ζ ^ r).re +
          ((m : ℝ) + 1) * ∑ r ∈ Finset.Icc 1 (m + 2), term m r * (ζ ^ r).re := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hcoeff_m m r (Finset.mem_Icc.mp hr).1]
        ring
      rw [hsum_eq]
      ring

/-- Two-point Legendre positive semidefiniteness on `S²`:
    for every `k : ℕ` and any finite set `pts : Fin N → Vec3` on `S²`,
    `0 ≤ ∑ i, ∑ j, P_k(⟨x_i, x_j⟩)`. -/
theorem two_point_legP_nonneg {N : ℕ} (pts : Fin N → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) (k : ℕ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, legP k (dot3 (pts i) (pts j)) := by
  have hterm : ∀ i j : Fin N,
      legP k (dot3 (pts i) (pts j)) =
      legAddSum k (pts i).2.2 (pts j).2.2 ⟨(pts i).1, (pts i).2.1⟩ ⟨(pts j).1, (pts j).2.1⟩ := by
    intro i j
    apply legP_addition
    · have hi := hs i; unfold OnUnitSphere dot3 at hi
      rw [Complex.normSq_apply]; simp only; linarith
    · have hj := hs j; unfold OnUnitSphere dot3 at hj
      rw [Complex.normSq_apply]; simp only; linarith
    · unfold dot3; simp [Complex.mul_re]; ring
  simp_rw [hterm, legAddSum]
  have hsplit :
      ∑ i : Fin N, ∑ j : Fin N,
        ((assocPoly k 0).eval (pts i).2.2 * (assocPoly k 0).eval (pts j).2.2 +
          2 * ∑ m ∈ Finset.Icc 1 k,
            addWt k m * (assocPoly k m).eval (pts i).2.2 * (assocPoly k m).eval (pts j).2.2 *
              (star ((⟨(pts i).1, (pts i).2.1⟩ : ℂ) ^ m) * (⟨(pts j).1, (pts j).2.1⟩ : ℂ) ^ m).re) =
      (∑ i : Fin N, (assocPoly k 0).eval (pts i).2.2) ^ 2 +
      2 * ∑ m ∈ Finset.Icc 1 k, addWt k m *
        Complex.normSq (∑ i : Fin N, (((assocPoly k m).eval (pts i).2.2 : ℝ) : ℂ) * (⟨(pts i).1, (pts i).2.1⟩ : ℂ) ^ m) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · simp_rw [← Finset.mul_sum]
      congr 1
      trans ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 k, ∑ j : Fin N,
          addWt k m * (assocPoly k m).eval (pts i).2.2 * (assocPoly k m).eval (pts j).2.2 *
            (star ((⟨(pts i).1, (pts i).2.1⟩ : ℂ) ^ m) * (⟨(pts j).1, (pts j).2.1⟩ : ℂ) ^ m).re
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let S : ℂ := ∑ i : Fin N, (((assocPoly k m).eval (pts i).2.2 : ℝ) : ℂ) * (⟨(pts i).1, (pts i).2.1⟩ : ℂ) ^ m
      have hS : Complex.normSq S = (star S * S).re := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      rw [hS]
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hmul :
          star ((((assocPoly k m).eval (pts i).2.2 : ℝ) : ℂ) * (⟨(pts i).1, (pts i).2.1⟩ : ℂ) ^ m) *
            ((((assocPoly k m).eval (pts j).2.2 : ℝ) : ℂ) * (⟨(pts j).1, (pts j).2.1⟩ : ℂ) ^ m) =
          (((assocPoly k m).eval (pts i).2.2 * (assocPoly k m).eval (pts j).2.2 : ℝ) : ℂ) *
            (star ((⟨(pts i).1, (pts i).2.1⟩ : ℂ) ^ m) * (⟨(pts j).1, (pts j).2.1⟩ : ℂ) ^ m) := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      rw [hmul, Complex.re_ofReal_mul]
      ring
  rw [hsplit]
  refine add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_))
  refine mul_nonneg ?_ (Complex.normSq_nonneg _)
  unfold addWt
  split_ifs <;> positivity

end LegendreAddition

/-! ### Master Bachoc–Vallentin 3-Point Spherical Code Upper Bound Theorem on `S²` -/

/-- Symmetrized three-point kernel `S_k^d(u, v, t)` for a rank-1 factor `v : Fin r → ℝ`:
    `(1/6) ∑_{6 perms} Q_k(a, b, c) * (∑ p, v_p T_p(a)) * (∑ q, v_q T_q(b))`. -/
noncomputable def symThreeKernel (k r : ℕ) (v : Fin r → ℝ) (u v' t : ℝ) : ℝ :=
  let fv (x : ℝ) := ∑ a : Fin r, v a * chebT a.1 x
  (1 / 3 : ℝ) * (Qk k u v' t * fv u * fv v'
                + Qk k u t v' * fv u * fv t
                + Qk k v' t u * fv v' * fv t)

/-- Univariate two-equal contribution of rank-1 factor `v` at harmonic level `k`:
    - `k = 0`: `fv(w)² + 2 * fv(1) * fv(w)`
    - `k ≥ 1`: `(1 - w²)^k * fv(w)²`. -/
def twoEqualKernel (k r : ℕ) (v : Fin r → ℝ) (w : ℝ) : ℝ :=
  let fv (x : ℝ) := ∑ a : Fin r, v a * chebT a.1 x
  if k = 0 then fv w * fv w + 2 * (∑ a : Fin r, v a) * fv w
  else (1 - w ^ 2) ^ k * (fv w * fv w)

/-- Diagonal (`x = y = z`) contribution of rank-1 factor `v` at harmonic level `k`:
    `(∑ v_a)²` for `k = 0`, and `0` for `k ≥ 1`. -/
def diagKernel (k r : ℕ) (v : Fin r → ℝ) : ℝ :=
  if k = 0 then (∑ a : Fin r, v a) ^ 2 else 0

/-- Exact triple-sum decomposition for a single rank-1 3-point factor `(k, v)` over `pts : Fin N → S²`. -/
lemma three_point_rank1_decomp {N : ℕ} (pts : Fin N → Vec3) (hs : ∀ i, OnUnitSphere (pts i))
    (k r : ℕ) (v : Fin r → ℝ) :
    0 ≤ (N : ℝ) * diagKernel k r v
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          twoEqualKernel k r v (dot3 (pts i) (pts j))
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          symThreeKernel k r v (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m)) := by
  let fv (x : ℝ) := ∑ a : Fin r, v a * chebT a.1 x
  have hfv1 : fv 1 = ∑ a : Fin r, v a := by
    dsimp only [fv]; refine Finset.sum_congr rfl fun a _ => by rw [chebT_one, mul_one]
  let G (i j m : Fin N) : ℝ :=
    fv (dot3 (pts i) (pts j)) * fv (dot3 (pts i) (pts m)) *
      Qk k (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))
  have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N, G i j m :=
    three_point_rank1_nonneg pts hs k r v
  -- Split `(i, j, m)` into: (a) `j = i ∧ m = i`, (b) `j = i ∧ m ≠ i`, (c) `j ≠ i ∧ m = i`,
  -- (d) `j ≠ i ∧ m = j`, (e) `i, j, m` pairwise distinct!
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N, G i j m =
      (N : ℝ) * diagKernel k r v
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, twoEqualKernel k r v (dot3 (pts i) (pts j))
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j, G i j m := by
    have hinner : ∀ i : Fin N, ∑ j : Fin N, ∑ m : Fin N, G i j m =
        G i i i
        + ∑ m ∈ Finset.univ.erase i, G i i m
        + ∑ j ∈ Finset.univ.erase i, G i j i
        + ∑ j ∈ Finset.univ.erase i, G i j j
        + ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j, G i j m := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : ∀ j ∈ Finset.univ.erase i,
          ∑ m : Fin N, G i j m = G i j i + G i j j + ∑ m ∈ (Finset.univ.erase i).erase j, G i j m := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        ring
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_add_distrib]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
    -- Evaluate `G i i i`, `G i i j + G i j i + G i j j`:
    have hdiag_i : ∀ i : Fin N, G i i i = diagKernel k r v := by
      intro i
      dsimp only [G, diagKernel]
      rw [hs i, hfv1]
      cases k with
      | zero => simp [Qk, sq]
      | succ k' => rw [Qk_one_left (k' + 1) (by omega) 1]; simp
    have htwo_ij : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        G i i j + G i j i + G i j j = twoEqualKernel k r v (dot3 (pts i) (pts j)) := by
      intro i j _
      dsimp only [G, twoEqualKernel]
      rw [hs i, hs j, hfv1]
      cases k with
      | zero => simp only [Qk, ↓reduceIte]; ring
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [dot3_comm (pts j) (pts i), Qk_one_left (k' + 1) (by omega), Qk_one_right (k' + 1) (by omega), Qk_diag]
        ring
    have hsum_diag : ∑ i : Fin N, G i i i = (N : ℝ) * diagKernel k r v := by
      simp_rw [hdiag_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_two :
        (∑ i : Fin N, ∑ m ∈ Finset.univ.erase i, G i i m)
        + (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, G i j i)
        + (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, G i j j) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, twoEqualKernel k r v (dot3 (pts i) (pts j)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => htwo_ij i j hj
    linarith
  -- Symmetrize the distinct-triple sum over the 3 cyclic shifts of `(i, j, m)`!
  have hsym : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j, G i j m =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
        symThreeKernel k r v (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m)) := by
    have hT_eq : ∀ (H : Fin N → Fin N → Fin N → ℝ),
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j, H i j m =
        ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N, if i ≠ j ∧ i ≠ m ∧ j ≠ m then H i j m else 0 := by
      intro H
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Finset.univ.erase i = Finset.univ.filter (fun j : Fin N => i ≠ j) by
        ext j; simp [ne_comm]]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · rw [ite_eq_left_iff.mpr (fun h => absurd hij h)]
        rw [show (Finset.univ.filter (fun j : Fin N => i ≠ j)).erase j =
            Finset.univ.filter (fun m : Fin N => i ≠ m ∧ j ≠ m) by
          ext m; simp [ne_comm, and_comm]]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : i ≠ m ∧ j ≠ m
        · rw [ite_eq_left_iff.mpr (fun h => absurd hm h),
              ite_eq_left_iff.mpr (fun h => absurd ⟨hij, hm⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hm),
              ite_eq_right_iff.mpr (fun h => absurd h.2 hm)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
        symm
        exact Finset.sum_eq_zero fun m _ => ite_eq_right_iff.mpr (fun h => absurd h.1 hij)
    rw [hT_eq G, hT_eq (fun i j m => symThreeKernel k r v (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m)))]
    let S (H : Fin N → Fin N → Fin N → ℝ) :=
      ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N, if i ≠ j ∧ i ≠ m ∧ j ≠ m then H i j m else 0
    change S G = S (fun i j m => symThreeKernel k r v (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m)))
    have hcyc2 : S G = S (fun i j m => G m i j) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      trans ∑ j : Fin N, ∑ m : Fin N, ∑ i : Fin N, if i ≠ j ∧ i ≠ m ∧ j ≠ m then G i j m else 0
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · have h' : c ≠ a ∧ c ≠ b ∧ a ≠ b := ⟨h.2.1.symm, h.2.2.symm, h.1⟩
        simp [h, h']
      · have h' : ¬(c ≠ a ∧ c ≠ b ∧ a ≠ b) := fun ⟨x, y, z⟩ => h ⟨z, x.symm, y.symm⟩
        simp [h, h']
    have hcyc1 : S G = S (fun i j m => G j m i) := by
      dsimp only [S]
      trans ∑ i : Fin N, ∑ m : Fin N, ∑ j : Fin N, if i ≠ j ∧ i ≠ m ∧ j ≠ m then G i j m else 0
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · have h' : b ≠ c ∧ b ≠ a ∧ c ≠ a := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
        simp [h, h']
      · have h' : ¬(b ≠ c ∧ b ≠ a ∧ c ≠ a) := fun ⟨x, y, z⟩ => h ⟨y.symm, z.symm, x⟩
        simp [h, h']
    have havg : S G = (1 / 3 : ℝ) * (S G + S (fun i j m => G j m i) + S (fun i j m => G m i j)) := by
      linarith [hcyc1, hcyc2]
    rw [havg]
    dsimp only [S]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · dsimp only [G, symThreeKernel]
      rw [dot3_comm (pts j) (pts i), dot3_comm (pts m) (pts i), dot3_comm (pts m) (pts j),
        Qk_symm k (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m)),
        Qk_symm k (dot3 (pts j) (pts m)) (dot3 (pts i) (pts j))]
      ring
    · ring
  linarith

/-- Structure encoding a factorized 3-point Bachoc–Vallentin certificate at degree `d`.
    Each harmonic block `F_k` is given as a list of `(weight ≥ 0, vector)` rank-1 factors,
    so `F_k ≽ 0` holds by construction with zero matrix inversion in the kernel! -/
structure Factor3 where
  k : ℕ
  r : ℕ
  wt : ℝ
  wt_nonneg : 0 ≤ wt
  v : Fin r → ℝ

/-- **Master Bachoc–Vallentin 3-Point Spherical Code Upper Bound Theorem on `S²`.**
    If `pts : Fin N → S²` has all pairwise inner products `≤ c`, and a certificate `(a, factors)`
    satisfies:
    1. `U(w) ≤ 0` for all `w ∈ [-1, c]`,
    2. `T(u, v, t) ≤ 0` for all `(u, v, t) ∈ Δ_c`,
    then `N ≤ 1 + ∑ a_k + ∑_{f ∈ factors} f.wt * diagKernel f.k f.r f.v`.
    In particular, if this RHS `< N`, then NO `N`-point spherical code on `S²` has max cosine `≤ c`! -/
theorem bv_three_point_bound {N : ℕ} (hN : 1 ≤ N) (c : ℝ)
    (a : List (ℕ × ℝ)) (ha : ∀ p ∈ a, 0 ≤ p.2)
    (factors : List Factor3)
    (huni : ∀ w : ℝ, -1 ≤ w → w ≤ c →
      1 + (a.map fun p => p.2 * legP p.1 w).sum
        + (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v w).sum ≤ 0)
    (htri : ∀ u v t : ℝ, -1 ≤ u → u ≤ c → -1 ≤ v → v ≤ c → -1 ≤ t → t ≤ c →
      0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 →
      (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v u v t).sum ≤ 0)
    (hbound : 1 + (a.map fun p => p.2).sum
      + (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum < (N : ℝ))
    (pts : Fin N → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin N, i ≠ j ∧ c < dot3 (pts i) (pts j) := by
  by_contra hno
  push Not at hno
  -- Step 1: 2-point PSD sum ≥ 0
  have h2_psd : 0 ≤ (N : ℝ) * (a.map fun p => p.2).sum
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (a.map fun p => p.2 * legP p.1 (dot3 (pts i) (pts j))).sum := by
    have h2_raw : 0 ≤ (a.map fun p => p.2 * ∑ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j))).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact mul_nonneg (ha p hp) (two_point_legP_nonneg pts hs p.1)
    have h2_split : ∀ (l : List (ℕ × ℝ)),
        (l.map fun p => p.2 * ∑ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j))).sum =
        (N : ℝ) * (l.map fun p => p.2).sum
        + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (l.map fun p => p.2 * legP p.1 (dot3 (pts i) (pts j))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hsplit_p : ∑ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j)) =
            (N : ℝ) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, legP p.1 (dot3 (pts i) (pts j)) := by
          have h1 : ∀ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j)) =
              1 + ∑ j ∈ Finset.univ.erase i, legP p.1 (dot3 (pts i) (pts j)) := by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hs i, legP_one]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        have hdist : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (p.2 * legP p.1 (dot3 (pts i) (pts j)) + (ps.map fun q => q.2 * legP q.1 (dot3 (pts i) (pts j))).sum) =
            p.2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, legP p.1 (dot3 (pts i) (pts j))) +
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (ps.map fun q => q.2 * legP q.1 (dot3 (pts i) (pts j))).sum := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        rw [hsplit_p, hdist, ih]
        ring
    linarith [h2_split a]
  -- Step 2: 3-point PSD sum ≥ 0
  have h3_psd : 0 ≤ (N : ℝ) * (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v (dot3 (pts i) (pts j))).sum
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v
            (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))).sum := by
    have haux : ∀ (fs : List Factor3),
        0 ≤ (N : ℝ) * (fs.map fun f => f.wt * diagKernel f.k f.r f.v).sum
        + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (fs.map fun f => f.wt * twoEqualKernel f.k f.r f.v (dot3 (pts i) (pts j))).sum
        + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
            (fs.map fun f => f.wt * symThreeKernel f.k f.r f.v
              (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))).sum := by
      intro fs
      induction fs with
      | nil => simp
      | cons f rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hf := mul_nonneg f.wt_nonneg (three_point_rank1_decomp pts hs f.k f.r f.v)
        linarith
    exact haux factors
  -- Step 3: Upper bound from `huni` over all `N * (N - 1)` distinct ordered pairs!
  have hpair_sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (1 + (a.map fun p => p.2 * legP p.1 (dot3 (pts i) (pts j))).sum
         + (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v (dot3 (pts i) (pts j))).sum) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact huni (dot3 (pts i) (pts j)) (neg_one_le_dot3 (hs i) (hs j)) (hno i j hij)
  have hpair_count : ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have h1 : ∀ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) - 1 := by
      intro i
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 4: Upper bound from `htri` over all distinct ordered triples!
  have htri_sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
      (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v
        (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))).sum ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun m hm => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hjm : j ≠ m := (Finset.mem_erase.mp hm).1.symm
    have him : i ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm
    exact htri _ _ _
      (neg_one_le_dot3 (hs i) (hs j)) (hno i j hij)
      (neg_one_le_dot3 (hs i) (hs m)) (hno i m him)
      (neg_one_le_dot3 (hs j) (hs m)) (hno j m hjm)
      (gram3_nonneg (hs i) (hs j) (hs m))
  -- Step 5: Combine!
  simp_rw [Finset.sum_add_distrib] at hpair_sum
  rw [hpair_count] at hpair_sum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcomb : (N : ℝ) * ((N : ℝ) - 1) ≤
      (N : ℝ) * (a.map fun p => p.2).sum
      + (N : ℝ) * (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum := by
    linarith
  have hdiv : (N : ℝ) ≤ 1 + (a.map fun p => p.2).sum
      + (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum := by
    nlinarith
  linarith

/-- Slack-tolerant Bachoc–Vallentin 3-Point Spherical Code Upper Bound Theorem on `S²`.
    Allows real polynomial slack parameters `ε2, ε3 : ℝ` on `[-1, c]` and `Δ_c` (instantiated with nonnegative `ℓ¹` bounds)
    to be absorbed cleanly into the final strict inequality `< N`, plus passes `0 ≤ 3 + 2(u+v+t)`
    directly from `‖pts i + pts j + pts m‖² ≥ 0`! -/
theorem bv_three_point_bound_slack {N : ℕ} (hN : 2 ≤ N) (c ε2 ε3 : ℝ)
    (a : List (ℕ × ℝ)) (ha : ∀ p ∈ a, 0 ≤ p.2)
    (factors : List Factor3)
    (huni : ∀ w : ℝ, -1 ≤ w → w ≤ c →
      1 + (a.map fun p => p.2 * legP p.1 w).sum
        + (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v w).sum ≤ ε2)
    (htri : ∀ u v t : ℝ, -1 ≤ u → u ≤ c → -1 ≤ v → v ≤ c → -1 ≤ t → t ≤ c →
      0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 →
      0 ≤ 3 + 2 * (u + v + t) →
      (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v u v t).sum ≤ ε3)
    (hbound : 1 + (a.map fun p => p.2).sum
      + (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
      + ((N : ℝ) - 1) * ε2 + ((N : ℝ) - 1) * ((N : ℝ) - 2) * ε3 < (N : ℝ))
    (pts : Fin N → Vec3) (hs : ∀ i, OnUnitSphere (pts i)) :
    ∃ i j : Fin N, i ≠ j ∧ c < dot3 (pts i) (pts j) := by
  by_contra hno
  push Not at hno
  have hN1 : 1 ≤ N := by omega
  have h2_psd : 0 ≤ (N : ℝ) * (a.map fun p => p.2).sum
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (a.map fun p => p.2 * legP p.1 (dot3 (pts i) (pts j))).sum := by
    have h2_raw : 0 ≤ (a.map fun p => p.2 * ∑ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j))).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact mul_nonneg (ha p hp) (two_point_legP_nonneg pts hs p.1)
    have h2_split : ∀ (l : List (ℕ × ℝ)),
        (l.map fun p => p.2 * ∑ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j))).sum =
        (N : ℝ) * (l.map fun p => p.2).sum
        + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (l.map fun p => p.2 * legP p.1 (dot3 (pts i) (pts j))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hsplit_p : ∑ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j)) =
            (N : ℝ) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, legP p.1 (dot3 (pts i) (pts j)) := by
          have h1 : ∀ i : Fin N, ∑ j : Fin N, legP p.1 (dot3 (pts i) (pts j)) =
              1 + ∑ j ∈ Finset.univ.erase i, legP p.1 (dot3 (pts i) (pts j)) := by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hs i, legP_one]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        have hdist : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (p.2 * legP p.1 (dot3 (pts i) (pts j)) + (ps.map fun q => q.2 * legP q.1 (dot3 (pts i) (pts j))).sum) =
            p.2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, legP p.1 (dot3 (pts i) (pts j))) +
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (ps.map fun q => q.2 * legP q.1 (dot3 (pts i) (pts j))).sum := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        rw [hsplit_p, hdist, ih]
        ring
    linarith [h2_split a]
  have h3_psd : 0 ≤ (N : ℝ) * (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v (dot3 (pts i) (pts j))).sum
      + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v
            (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))).sum := by
    have haux : ∀ (fs : List Factor3),
        0 ≤ (N : ℝ) * (fs.map fun f => f.wt * diagKernel f.k f.r f.v).sum
        + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (fs.map fun f => f.wt * twoEqualKernel f.k f.r f.v (dot3 (pts i) (pts j))).sum
        + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
            (fs.map fun f => f.wt * symThreeKernel f.k f.r f.v
              (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))).sum := by
      intro fs
      induction fs with
      | nil => simp
      | cons f rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hf := mul_nonneg f.wt_nonneg (three_point_rank1_decomp pts hs f.k f.r f.v)
        linarith
    exact haux factors
  have hpair_count : ∀ (val : ℝ), ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, val =
      (N : ℝ) * ((N : ℝ) - 1) * val := by
    intro val
    have h1 : ∀ i : Fin N, ∑ _j ∈ Finset.univ.erase i, val = ((N : ℝ) - 1) * val := by
      intro i
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN1, Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htri_count : ∀ (val : ℝ),
      ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, ∑ _m ∈ (Finset.univ.erase _i).erase _j, val =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * val := by
    intro val
    have h2 : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        ∑ _m ∈ (Finset.univ.erase i).erase j, val = ((N : ℝ) - 2) * val := by
      intro i j hj
      rw [Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((N - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        have hsub : N - 1 - 1 = N - 2 := by omega
        rw [hsub, Nat.cast_sub hN]; norm_num
      rw [hcast]
    have h1 : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ∑ _m ∈ (Finset.univ.erase i).erase j, val = ((N : ℝ) - 1) * (((N : ℝ) - 2) * val) := by
      intro i
      rw [Finset.sum_congr rfl (h2 i), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hN1, Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpair_sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (1 + (a.map fun p => p.2 * legP p.1 (dot3 (pts i) (pts j))).sum
         + (factors.map fun f => f.wt * twoEqualKernel f.k f.r f.v (dot3 (pts i) (pts j))).sum) ≤
      (N : ℝ) * ((N : ℝ) - 1) * ε2 := by
    calc _ ≤ ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, ε2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          exact huni (dot3 (pts i) (pts j)) (neg_one_le_dot3 (hs i) (hs j)) (hno i j hij)
      _ = _ := hpair_count ε2
  have hsum3_nonneg : ∀ x y z : Vec3, OnUnitSphere x → OnUnitSphere y → OnUnitSphere z →
      0 ≤ 3 + 2 * (dot3 x y + dot3 x z + dot3 y z) := by
    intro x y z hx hy hz
    have hsq : 0 ≤ (x.1 + y.1 + z.1) ^ 2 + (x.2.1 + y.2.1 + z.2.1) ^ 2 + (x.2.2 + y.2.2 + z.2.2) ^ 2 := by
      positivity
    unfold OnUnitSphere at hx hy hz
    unfold dot3 at hx hy hz ⊢
    linarith
  have htri_sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
      (factors.map fun f => f.wt * symThreeKernel f.k f.r f.v
        (dot3 (pts i) (pts j)) (dot3 (pts i) (pts m)) (dot3 (pts j) (pts m))).sum ≤
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ε3 := by
    calc _ ≤ ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, ∑ _m ∈ (Finset.univ.erase _i).erase _j, ε3 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hjm : j ≠ m := (Finset.mem_erase.mp hm).1.symm
          have him : i ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm
          exact htri _ _ _
            (neg_one_le_dot3 (hs i) (hs j)) (hno i j hij)
            (neg_one_le_dot3 (hs i) (hs m)) (hno i m him)
            (neg_one_le_dot3 (hs j) (hs m)) (hno j m hjm)
            (gram3_nonneg (hs i) (hs j) (hs m))
            (hsum3_nonneg (pts i) (pts j) (pts m) (hs i) (hs j) (hs m))
      _ = _ := htri_count ε3
  simp_rw [Finset.sum_add_distrib] at hpair_sum
  rw [hpair_count 1, mul_one] at hpair_sum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcomb : (N : ℝ) * ((N : ℝ) - 1) ≤
      (N : ℝ) * (a.map fun p => p.2).sum
      + (N : ℝ) * (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
      + (N : ℝ) * ((N : ℝ) - 1) * ε2
      + (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ε3 := by
    linarith
  have hdiv : (N : ℝ) ≤ 1 + (a.map fun p => p.2).sum
      + (factors.map fun f => f.wt * diagKernel f.k f.r f.v).sum
      + ((N : ℝ) - 1) * ε2 + ((N : ℝ) - 1) * ((N : ℝ) - 2) * ε3 := by
    nlinarith
  linarith

end TammesBV
