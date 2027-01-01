/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Product formulas for a commutator in DB-QITE

Equations (10) and (13) of [Zander et al.](https://arxiv.org/abs/2504.01065v1)
approximate the exponential of `-s[A,B]` by four and six rotations respectively.
We use the actual ordered products, with no Hermiticity or commutation hypotheses.
The bounds below use the operator norm induced by the Euclidean norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Asymptotics Topology
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Papers.GroundDBrak24.MainResults.HigherOrder (goldPhi goldPhi_sq_add
  goldPhi_pos goldPhi_lt_one)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coefficient `(√5 − 1)/2` in the six-factor formula. -/
abbrev golden : ℝ := goldPhi

/-- The four exponentials in Eq. (10), including the final inverse rotation. -/
def groupProduct (A B : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  let t := (Real.sqrt s : ℂ) * Complex.I
  exp (t • A) * exp (t • B) * exp (-t • A) * exp (-t • B)

/-- The six exponentials of Eq. (13) in matrix product order.
The rightmost factor is included before removing any state-dependent phase. -/
def higherProduct (A B : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  let r := Real.sqrt s
  exp ((((golden * r : ℝ) : ℂ) * Complex.I) • A) *
    exp ((((golden * r : ℝ) : ℂ) * Complex.I) • B) *
    exp ((((-r : ℝ) : ℂ) * Complex.I) • A) *
    exp ((((-((1 + golden) * r) : ℝ) : ℂ) * Complex.I) • B) *
    exp (((((1 - golden) * r : ℝ) : ℂ) * Complex.I) • A) *
    exp (((r : ℂ) * Complex.I) • B)

private def four (X Y : Matrix ι ι ℂ) := [X, Y, -X, -Y]

private def six (p : ℝ) (X Y : Matrix ι ι ℂ) :=
  [p • X, p • Y, -X, (-(1 + p)) • Y, (1 - p) • X, Y]

private theorem four_coefficients (X Y : Matrix ι ι ℂ) :
    suzukiSeries (four X Y) 1 = 0 ∧ suzukiSeries (four X Y) 2 = X * Y - Y * X := by
  have n₁ : suzukiSeries ([] : List (Matrix ι ι ℂ)) 1 = 0 := rfl
  have n₂ : suzukiSeries ([] : List (Matrix ι ι ℂ)) 2 = 0 := rfl
  simp only [four, suzukiSeries_cons_one, suzukiSeries_cons_two, n₁, n₂,
    sq, mul_add, mul_neg, neg_mul, mul_zero]
  constructor <;> module

-- The quadratic term is independent of p. The cubic coefficient is a
-- scalar multiple of [X+Y,[X,Y]], so p²+p=1 is precisely the cancellation
-- used by the higher-order formula.
private theorem six_coefficients (p : ℝ) (X Y : Matrix ι ι ℂ) :
    suzukiSeries (six p X Y) 1 = 0 ∧
    suzukiSeries (six p X Y) 2 = X * Y - Y * X ∧
    suzukiSeries (six p X Y) 3 =
      ((p ^ 2 + p - 1) / 2) •
        ((X + Y) * (X * Y - Y * X) - (X * Y - Y * X) * (X + Y)) := by
  have n₁ : suzukiSeries ([] : List (Matrix ι ι ℂ)) 1 = 0 := rfl
  have n₂ : suzukiSeries ([] : List (Matrix ι ι ℂ)) 2 = 0 := rfl
  have n₃ : suzukiSeries ([] : List (Matrix ι ι ℂ)) 3 = 0 := rfl
  simp only [six, suzukiSeries_cons_one, suzukiSeries_cons_two, suzukiSeries_cons_three,
    n₁, n₂, n₃, pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg,
    neg_mul, mul_zero, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine ⟨by module, by module, by module⟩

private theorem orientation (A B : Matrix ι ι ℂ) :
    (Complex.I • A) * (Complex.I • B) - (Complex.I • B) * (Complex.I • A) =
      -(A * B - B * A) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub_neg]
  abel

private theorem rotation (A : Matrix ι ι ℂ) (r : ℝ) :
    exp (r • (Complex.I • A)) = exp (((r : ℂ) * Complex.I) • A) := by
  rw [← Complex.coe_smul, smul_smul]

private theorem scaled_rotation (A : Matrix ι ι ℂ) (p r : ℝ) :
    exp (r • (p • (Complex.I • A))) = exp ((((p * r : ℝ) : ℂ) * Complex.I) • A) := by
  rw [smul_smul, mul_comm r p, rotation]

private theorem inverse_rotation (A : Matrix ι ι ℂ) (r : ℝ) :
    exp (r • -(Complex.I • A)) = exp ((((-r : ℝ) : ℂ) * Complex.I) • A) := by
  rw [smul_neg, ← neg_smul, rotation]

private theorem four_product (A B : Matrix ι ι ℂ) (s : ℝ) :
    suzukiExponentialWord (four (Complex.I • A) (Complex.I • B)) (Real.sqrt s) =
      groupProduct A B s := by
  simp only [suzukiExponentialWord, four, groupProduct, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, rotation, inverse_rotation, Complex.ofReal_neg, neg_mul,
    Matrix.mul_one, Matrix.mul_assoc]

private theorem six_product (A B : Matrix ι ι ℂ) (s : ℝ) :
    suzukiExponentialWord (six golden (Complex.I • A) (Complex.I • B)) (Real.sqrt s) =
      higherProduct A B s := by
  simp only [suzukiExponentialWord, six, higherProduct, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, rotation, scaled_rotation, inverse_rotation, neg_mul,
    Matrix.mul_one, Matrix.mul_assoc]

private theorem four_mass (A B : Matrix ι ι ℂ) :
    suzukiMass (four (Complex.I • A) (Complex.I • B)) = 2 * (‖A‖ + ‖B‖) := by
  simp [four, suzukiMass, norm_smul]
  ring

private theorem six_mass (A B : Matrix ι ι ℂ) :
    suzukiMass (six golden (Complex.I • A) (Complex.I • B)) =
      2 * (‖A‖ + (1 + golden) * ‖B‖) := by
  have hp : 0 < golden := goldPhi_pos
  have hq : golden < 1 := goldPhi_lt_one
  simp only [six, suzukiMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    norm_smul, Complex.norm_I, one_mul, norm_neg, Real.norm_eq_abs, abs_of_pos hp,
    abs_of_pos (sub_pos.mpr hq), abs_of_pos (show 0 < 1 + golden by positivity)]
  ring

-- Factor the power of t out of the existing exponential-word Taylor tail.
private theorem word_remainder (xs : List (Matrix ι ι ℂ)) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    let M := suzukiMass xs
    ‖suzukiExponentialWord xs t - ∑ j ∈ Finset.range m, t ^ j • suzukiSeries xs j‖ ≤
      Real.exp M * M ^ m / m.factorial * t ^ m := by
  intro M
  have hM : 0 ≤ M := general_trotter_mass_nonneg xs
  have h := general_trotter_taylor_tail xs t m
  rw [abs_of_nonneg ht] at h
  refine h.trans ?_
  calc
    _ ≤ Real.exp M * (t * M) ^ m / (m.factorial : ℝ) := by
      have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left hM ht₁)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem ideal_remainder (C : Matrix ι ι ℂ) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖exp ((-s) • C) - (1 + s • (-C))‖ ≤ Real.exp ‖C‖ * ‖C‖ ^ 2 / 2 * s ^ 2 := by
  have h := word_remainder [-C] 2 hs hs₁
  norm_num [suzukiMass, suzukiExponentialWord, Finset.sum_range_succ,
    Nat.factorial, neg_smul] at h ⊢
  exact h

private theorem compare_word (xs : List (Matrix ι ι ℂ)) (C : Matrix ι ι ℂ) (m : ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hpow : s ^ 2 ≤ Real.sqrt s ^ m)
    (hpoly : (∑ j ∈ Finset.range m, Real.sqrt s ^ j • suzukiSeries xs j) = 1 + s • (-C)) :
    let M := suzukiMass xs
    ‖suzukiExponentialWord xs (Real.sqrt s) - exp ((-s) • C)‖ ≤
      (Real.exp M * M ^ m / m.factorial + Real.exp ‖C‖ * ‖C‖ ^ 2 / 2) * Real.sqrt s ^ m := by
  intro M
  have hr₁ : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs₁
  have hw := word_remainder xs m (Real.sqrt_nonneg s) hr₁
  dsimp only at hw
  rw [hpoly] at hw
  have he := ideal_remainder C hs hs₁
  rw [norm_sub_rev] at he
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 + s • (-C)) _).trans
    (add_le_add hw (he.trans (mul_le_mul_of_nonneg_left hpow (by positivity))))

/-- Equation (10) with an explicit `s^(3/2)` operator-norm bound for the
group commutator. The constant depends only on the two input norms and
their commutator norm. This holds for arbitrary finite complex matrices. -/
theorem group_error (A B : Matrix ι ι ℂ) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let M := 2 * (‖A‖ + ‖B‖)
    let D := ‖A * B - B * A‖
    ‖groupProduct A B s - exp ((-s) • (A * B - B * A))‖ ≤
      (Real.exp M * M ^ 3 / 6 + Real.exp D * D ^ 2 / 2) * s ^ ((3 : ℝ) / 2) := by
  intro M D
  obtain ⟨h₁, h₂⟩ := four_coefficients (Complex.I • A) (Complex.I • B)
  rw [orientation] at h₂
  have hp : s ^ 2 ≤ Real.sqrt s ^ 3 := by
    have h : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs₁
    have ht := pow_le_pow_of_le_one (Real.sqrt_nonneg s) h (show (3 : ℕ) ≤ 4 by decide)
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hs] at ht
    exact ht
  have hb := compare_word (four (Complex.I • A) (Complex.I • B)) (A * B - B * A) 3 hs hs₁ hp
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      one_smul, suzukiSeries_zero, h₁, smul_zero, add_zero, h₂, Real.sq_sqrt hs])
  have hr : Real.sqrt s ^ 3 = s ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs]
    norm_num
  dsimp only at hb
  rw [four_product, four_mass, hr, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hb
  exact hb

/-- Equation (13) with an explicit quadratic error bound. The identity
`golden² + golden = 1` cancels the entire cubic coefficient in `√s`. The
estimate compares matrices, before acting on any state or removing a phase. -/
theorem higher_error (A B : Matrix ι ι ℂ) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let M := 2 * (‖A‖ + (1 + golden) * ‖B‖)
    let D := ‖A * B - B * A‖
    ‖higherProduct A B s - exp ((-s) • (A * B - B * A))‖ ≤
      (Real.exp M * M ^ 4 / 24 + Real.exp D * D ^ 2 / 2) * s ^ 2 := by
  intro M D
  obtain ⟨h₁, h₂, h₃⟩ := six_coefficients golden (Complex.I • A) (Complex.I • B)
  rw [orientation] at h₂
  rw [show golden ^ 2 + golden = 1 from goldPhi_sq_add, sub_self, zero_div, zero_smul] at h₃
  have hr : Real.sqrt s ^ 4 = s ^ 2 := by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hs]
  have hb := compare_word (six golden (Complex.I • A) (Complex.I • B)) (A * B - B * A) 4
    hs hs₁ hr.ge (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul,
        suzukiSeries_zero, h₁, smul_zero, add_zero, h₂, h₃, Real.sq_sqrt hs])
  dsimp only at hb
  rw [six_product, six_mass, hr, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hb
  exact hb

/-- The right-hand orders at zero in Eqs. (10) and (13). The two products
approximate the same commutator exponential. The bounds `group_error` and
`higher_error` give constants valid on the full unit interval. -/
theorem product_orders (A B : Matrix ι ι ℂ) :
    (fun s : ℝ => groupProduct A B s - exp ((-s) • (A * B - B * A)))
      =O[𝓝[≥] (0 : ℝ)] (fun s => s ^ ((3 : ℝ) / 2)) ∧
    (fun s : ℝ => higherProduct A B s - exp ((-s) • (A * B - B * A)))
      =O[𝓝[≥] (0 : ℝ)] (fun s => s ^ 2) := by
  have small : ∀ᶠ s in 𝓝[≥] (0 : ℝ), s ∈ Set.Icc (0 : ℝ) 1 :=
    Icc_mem_nhdsGE zero_lt_one
  let M := 2 * (‖A‖ + ‖B‖)
  let L := 2 * (‖A‖ + (1 + golden) * ‖B‖)
  let D := ‖A * B - B * A‖
  constructor
  · refine Asymptotics.IsBigO.of_bound
      (Real.exp M * M ^ 3 / 6 + Real.exp D * D ^ 2 / 2) ?_
    filter_upwards [small] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
    exact group_error A B hs.1 hs.2
  · refine Asymptotics.IsBigO.of_bound
      (Real.exp L * L ^ 4 / 24 + Real.exp D * D ^ 2 / 2) ?_
    filter_upwards [small] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact higher_error A B hs.1 hs.2

end Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder
