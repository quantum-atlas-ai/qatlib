/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Conditional energy for a finite reference with a density defect

For a joint reference on finite alphabets, `PairRef` records the marginals and
the reference density relative to their product. The density defect controls
cross-correlation and the sum of the two conditional energies. The module
also proves relative entropy factorization for a positive product reference.
-/

@[expose] public section

namespace Qatlib.Concepts.FiniteProb.RelativeEntropy

set_option autoImplicit false

open Finset Real

variable {A C : Type*} [Fintype A] [Fintype C]

/-- A finite classical reference on `A × C`, as marginals times a nonnegative
defect factor. The centering identities are the marginal conditions. -/
structure PairRef (A C : Type*) [Fintype A] [Fintype C] where
  margA : A → ℝ
  margC : C → ℝ
  ratio : A → C → ℝ
  defect : ℝ
  margA_nonneg : ∀ a, 0 ≤ margA a
  margC_nonneg : ∀ c, 0 ≤ margC c
  ratio_nonneg : ∀ a c, 0 ≤ ratio a c
  sum_margA : ∑ a, margA a = 1
  sum_margC : ∑ c, margC c = 1
  ratio_center_A : ∀ a, ∑ c, margC c * (ratio a c - 1) = 0
  ratio_center_C : ∀ c, ∑ a, margA a * (ratio a c - 1) = 0
  defect_nonneg : 0 ≤ defect
  ratio_defect : ∀ a c, |ratio a c - 1| ≤ defect

/-- Joint weight of a commuting finite reference. -/
def mass (R : PairRef A C) (a : A) (c : C) : ℝ :=
  R.margA a * R.margC c * R.ratio a c

/-- Each row of the defect factor is a probability kernel. -/
lemma sum_margC_ratio (R : PairRef A C) (a : A) :
    ∑ c, R.margC c * R.ratio a c = 1 := by
  have hsplit : ∑ c, R.margC c * R.ratio a c =
      ∑ c, (R.margC c * (R.ratio a c - 1) + R.margC c) := by
    refine sum_congr rfl fun c _ => ?_
    ring
  rw [hsplit, sum_add_distrib, R.ratio_center_A a, R.sum_margC, zero_add]

/-- Each column of the defect factor is a probability kernel. -/
lemma sum_margA_ratio (R : PairRef A C) (c : C) :
    ∑ a, R.margA a * R.ratio a c = 1 := by
  have hsplit : ∑ a, R.margA a * R.ratio a c =
      ∑ a, (R.margA a * (R.ratio a c - 1) + R.margA a) := by
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hsplit, sum_add_distrib, R.ratio_center_C c, R.sum_margA, zero_add]

/-- The joint weight is nonnegative. -/
lemma mass_nonneg (R : PairRef A C) (a : A) (c : C) : 0 ≤ mass R a c := by
  unfold mass
  exact mul_nonneg (mul_nonneg (R.margA_nonneg a) (R.margC_nonneg c)) (R.ratio_nonneg a c)

/-- Summing out `C` recovers a function of `A`. -/
lemma sum_mass_left (R : PairRef A C) (f : A → ℝ) :
    ∑ a, ∑ c, mass R a c * f a = ∑ a, R.margA a * f a := by
  refine sum_congr rfl fun a _ => ?_
  calc
    ∑ c, mass R a c * f a
        = ∑ c, R.margA a * f a * (R.margC c * R.ratio a c) := by
          refine sum_congr rfl fun c _ => ?_
          unfold mass
          ring
    _ = R.margA a * f a * ∑ c, R.margC c * R.ratio a c := by rw [← mul_sum]
    _ = R.margA a * f a := by rw [sum_margC_ratio, mul_one]

/-- Summing out `A` recovers a function of `C`. -/
lemma sum_mass_right (R : PairRef A C) (g : C → ℝ) :
    ∑ a, ∑ c, mass R a c * g c = ∑ c, R.margC c * g c := by
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  calc
    ∑ a, mass R a c * g c
        = ∑ a, R.margC c * g c * (R.margA a * R.ratio a c) := by
          refine sum_congr rfl fun a _ => ?_
          unfold mass
          ring
    _ = R.margC c * g c * ∑ a, R.margA a * R.ratio a c := by rw [← mul_sum]
    _ = R.margC c * g c := by rw [sum_margA_ratio, mul_one]

/-- A sum over a product type is the corresponding double sum. -/
lemma sum_pair (f : A → C → ℝ) :
    ∑ p : A × C, f p.1 p.2 = ∑ a, ∑ c, f a c := by
  rw [← univ_product_univ, sum_product']

/-- A separated double sum factors. -/
lemma sum_separated (u : A → ℝ) (v : C → ℝ) :
    ∑ a, ∑ c, u a * v c = (∑ a, u a) * ∑ c, v c := by
  simp_rw [← mul_sum]
  rw [← sum_mul]

/-- Weighted Cauchy–Schwarz, squared, for a nonnegative weight. -/
lemma weighted_inner_sq {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i * y i) ^ 2 ≤ (∑ i, w i * x i ^ 2) * ∑ i, w i * y i ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => √(w i) * x i) (fun i => √(w i) * y i)
  have hmul : ∑ i, (√(w i) * x i) * (√(w i) * y i) = ∑ i, w i * x i * y i := by
    refine sum_congr rfl fun i _ => ?_
    calc
      (√(w i) * x i) * (√(w i) * y i) = √(w i) ^ 2 * x i * y i := by ring
      _ = w i * x i * y i := by rw [sq_sqrt (hw i)]
  have hx : ∑ i, (√(w i) * x i) ^ 2 = ∑ i, w i * x i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    calc
      (√(w i) * x i) ^ 2 = √(w i) ^ 2 * x i ^ 2 := by ring
      _ = w i * x i ^ 2 := by rw [sq_sqrt (hw i)]
  have hy : ∑ i, (√(w i) * y i) ^ 2 = ∑ i, w i * y i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    calc
      (√(w i) * y i) ^ 2 = √(w i) ^ 2 * y i ^ 2 := by ring
      _ = w i * y i ^ 2 := by rw [sq_sqrt (hw i)]
  rw [hmul, hx, hy] at hcs
  exact hcs

/-- Cauchy–Schwarz for the joint weight. -/
lemma mass_inner_sq (R : PairRef A C) (u v : A → C → ℝ) :
    (∑ a, ∑ c, mass R a c * u a c * v a c) ^ 2 ≤
      (∑ a, ∑ c, mass R a c * u a c ^ 2) * ∑ a, ∑ c, mass R a c * v a c ^ 2 := by
  have h := weighted_inner_sq (fun p : A × C => mass R p.1 p.2)
    (fun p => u p.1 p.2) (fun p => v p.1 p.2) fun p => mass_nonneg R p.1 p.2
  rw [sum_pair (fun a c => mass R a c * u a c * v a c),
    sum_pair (fun a c => mass R a c * u a c ^ 2),
    sum_pair (fun a c => mass R a c * v a c ^ 2)] at h
  exact h

/-- Centering removes the product part of a separated covariance. -/
lemma cross_eq_centered (R : PairRef A C) (f : A → ℝ) (g : C → ℝ)
    (hf : ∑ a, R.margA a * f a = 0) (hg : ∑ c, R.margC c * g c = 0) :
    ∑ a, ∑ c, mass R a c * f a * g c =
      ∑ a, ∑ c, R.margA a * R.margC c * (R.ratio a c - 1) * f a * g c := by
  have hpoint : ∀ a c, mass R a c * f a * g c =
      R.margA a * R.margC c * (R.ratio a c - 1) * f a * g c +
        R.margA a * f a * (R.margC c * g c) := by
    intro a c
    unfold mass
    ring
  simp_rw [hpoint, sum_add_distrib]
  have hprod : ∑ a, ∑ c, R.margA a * f a * (R.margC c * g c) =
      (∑ a, R.margA a * f a) * ∑ c, R.margC c * g c :=
    sum_separated (fun a => R.margA a * f a) (fun c => R.margC c * g c)
  rw [hprod, hf, hg, zero_mul, add_zero]

/-- Absolute value of a nonnegative multiple. -/
lemma abs_mul_three (m z x y : ℝ) (hm : 0 ≤ m) :
    |m * z * x * y| = m * |z| * |x| * |y| := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm]

/-- The defect cross term is bounded by `δ` times the product weight. -/
lemma abs_cross_le (R : PairRef A C) (f : A → ℝ) (g : C → ℝ) :
    |∑ a, ∑ c, R.margA a * R.margC c * (R.ratio a c - 1) * f a * g c| ≤
      ∑ a, ∑ c, R.margA a * R.margC c * R.defect * |f a| * |g c| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun a _ => ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun c _ => ?_
  have hm : 0 ≤ R.margA a * R.margC c :=
    mul_nonneg (R.margA_nonneg a) (R.margC_nonneg c)
  rw [abs_mul_three (R.margA a * R.margC c) (R.ratio a c - 1) (f a) (g c) hm]
  have h1 : R.margA a * R.margC c * |R.ratio a c - 1| ≤
      R.margA a * R.margC c * R.defect :=
    mul_le_mul_of_nonneg_left (R.ratio_defect a c) hm
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (f a))
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg (g c))

/-- The constant defect factors out of the comparison sum. -/
lemma sum_factor_defect (R : PairRef A C) (f : A → ℝ) (g : C → ℝ) :
    ∑ a, ∑ c, R.margA a * R.margC c * R.defect * |f a| * |g c| =
      R.defect * ∑ a, ∑ c, R.margA a * R.margC c * |f a| * |g c| := by
  have hterm : ∀ a c, R.margA a * R.margC c * R.defect * |f a| * |g c| =
      R.defect * (R.margA a * R.margC c * |f a| * |g c|) := by
    intro a c
    ring
  simp_rw [hterm]
  simp_rw [← mul_sum]

/-- A single-variable square has the same energy under `mass` and under the
product of the marginals. -/
lemma sq_mass_left (R : PairRef A C) (f : A → ℝ) :
    ∑ a, ∑ c, mass R a c * f a ^ 2 =
      ∑ a, ∑ c, R.margA a * R.margC c * f a ^ 2 := by
  refine sum_congr rfl fun a _ => ?_
  have hL : ∑ c, mass R a c * f a ^ 2 = R.margA a * f a ^ 2 := by
    calc
      ∑ c, mass R a c * f a ^ 2
          = ∑ c, R.margA a * f a ^ 2 * (R.margC c * R.ratio a c) := by
            refine sum_congr rfl fun c _ => ?_
            unfold mass
            ring
      _ = R.margA a * f a ^ 2 * ∑ c, R.margC c * R.ratio a c := by rw [← mul_sum]
      _ = R.margA a * f a ^ 2 := by rw [sum_margC_ratio, mul_one]
  have hR : ∑ c, R.margA a * R.margC c * f a ^ 2 = R.margA a * f a ^ 2 := by
    calc
      ∑ c, R.margA a * R.margC c * f a ^ 2
          = ∑ c, R.margA a * f a ^ 2 * R.margC c := by
            refine sum_congr rfl fun c _ => ?_
            ring
      _ = R.margA a * f a ^ 2 * ∑ c, R.margC c := by rw [← mul_sum]
      _ = R.margA a * f a ^ 2 := by rw [R.sum_margC, mul_one]
  rw [hL, hR]

/-- The same comparison with the variables exchanged. -/
lemma sq_mass_right (R : PairRef A C) (g : C → ℝ) :
    ∑ a, ∑ c, mass R a c * g c ^ 2 =
      ∑ a, ∑ c, R.margA a * R.margC c * g c ^ 2 := by
  have hL : ∑ a, ∑ c, mass R a c * g c ^ 2 = ∑ c, R.margC c * g c ^ 2 := by
    simpa using sum_mass_right R fun c => g c ^ 2
  have hR : ∑ a, ∑ c, R.margA a * R.margC c * g c ^ 2 = ∑ c, R.margC c * g c ^ 2 := by
    have hform : ∑ a, ∑ c, R.margA a * R.margC c * g c ^ 2 =
        ∑ a, ∑ c, R.margA a * (R.margC c * g c ^ 2) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      ring
    rw [hform, sum_separated, R.sum_margA, one_mul]
  rw [hL, hR]

/-- Cauchy–Schwarz for the product of the marginals, in absolute values. -/
lemma cauchy_marginal (R : PairRef A C) (f : A → ℝ) (g : C → ℝ) :
    (∑ a, ∑ c, R.margA a * R.margC c * |f a| * |g c|) ^ 2 ≤
      (∑ a, ∑ c, R.margA a * R.margC c * f a ^ 2) *
        ∑ a, ∑ c, R.margA a * R.margC c * g c ^ 2 := by
  have hw : ∀ p : A × C, 0 ≤ R.margA p.1 * R.margC p.2 :=
    fun p => mul_nonneg (R.margA_nonneg p.1) (R.margC_nonneg p.2)
  have h := weighted_inner_sq (fun p : A × C => R.margA p.1 * R.margC p.2)
    (fun p => |f p.1|) (fun p => |g p.2|) hw
  simp_rw [sq_abs] at h
  rw [sum_pair (fun a c => R.margA a * R.margC c * |f a| * |g c|),
    sum_pair (fun a c => R.margA a * R.margC c * f a ^ 2),
    sum_pair (fun a c => R.margA a * R.margC c * g c ^ 2)] at h
  exact h

/-- Centered single-variable observables have correlation at most the defect. -/
theorem correlation_sq (R : PairRef A C) (f : A → ℝ) (g : C → ℝ)
    (hf : ∑ a, ∑ c, mass R a c * f a = 0)
    (hg : ∑ a, ∑ c, mass R a c * g c = 0) :
    (∑ a, ∑ c, mass R a c * f a * g c) ^ 2 ≤
      R.defect ^ 2 * (∑ a, ∑ c, mass R a c * f a ^ 2) *
        (∑ a, ∑ c, mass R a c * g c ^ 2) := by
  have hA : ∑ a, R.margA a * f a = 0 := by
    rw [sum_mass_left] at hf
    exact hf
  have hC : ∑ c, R.margC c * g c = 0 := by
    rw [sum_mass_right] at hg
    exact hg
  have hcross := cross_eq_centered R f g hA hC
  have habs := abs_cross_le R f g
  have hnn : 0 ≤ ∑ a, ∑ c, R.margA a * R.margC c * R.defect * |f a| * |g c| := by
    refine sum_nonneg fun a _ => sum_nonneg fun c _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (R.margA_nonneg a)
      (R.margC_nonneg c)) R.defect_nonneg) (abs_nonneg _)) (abs_nonneg _)
  have hsq :
      (∑ a, ∑ c, R.margA a * R.margC c * (R.ratio a c - 1) * f a * g c) ^ 2 ≤
        (∑ a, ∑ c, R.margA a * R.margC c * R.defect * |f a| * |g c|) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
  calc
    (∑ a, ∑ c, mass R a c * f a * g c) ^ 2
        = (∑ a, ∑ c, R.margA a * R.margC c * (R.ratio a c - 1) * f a * g c) ^ 2 := by
          rw [hcross]
    _ ≤ (∑ a, ∑ c, R.margA a * R.margC c * R.defect * |f a| * |g c|) ^ 2 := hsq
    _ = (R.defect * ∑ a, ∑ c, R.margA a * R.margC c * |f a| * |g c|) ^ 2 := by
          rw [sum_factor_defect]
    _ = R.defect ^ 2 * (∑ a, ∑ c, R.margA a * R.margC c * |f a| * |g c|) ^ 2 := by ring
    _ ≤ R.defect ^ 2 *
          ((∑ a, ∑ c, R.margA a * R.margC c * f a ^ 2) *
            ∑ a, ∑ c, R.margA a * R.margC c * g c ^ 2) := by
          exact mul_le_mul_of_nonneg_left (cauchy_marginal R f g) (sq_nonneg _)
    _ = R.defect ^ 2 * (∑ a, ∑ c, mass R a c * f a ^ 2) *
          (∑ a, ∑ c, mass R a c * g c ^ 2) := by
          rw [← sq_mass_left, ← sq_mass_right]
          ring

/-- Conditional expectation of `k` given `A`. -/
def condA (R : PairRef A C) (k : A → C → ℝ) (a : A) : ℝ :=
  ∑ c, R.margC c * R.ratio a c * k a c

/-- Conditional expectation of `k` given `C`. -/
def condC (R : PairRef A C) (k : A → C → ℝ) (c : C) : ℝ :=
  ∑ a, R.margA a * R.ratio a c * k a c

/-- Total energy of an observable. -/
def energy (R : PairRef A C) (k : A → C → ℝ) : ℝ :=
  ∑ a, ∑ c, mass R a c * k a c ^ 2

/-- Energy of the conditional expectation given `A`. -/
def energyA (R : PairRef A C) (k : A → C → ℝ) : ℝ :=
  ∑ a, R.margA a * condA R k a ^ 2

/-- Energy of the conditional expectation given `C`. -/
def energyC (R : PairRef A C) (k : A → C → ℝ) : ℝ :=
  ∑ c, R.margC c * condC R k c ^ 2

/-- The `A`-conditional energy is the joint energy of that function. -/
lemma energyA_as_joint (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * condA R k a ^ 2 = energyA R k := by
  simpa [energyA] using sum_mass_left R fun a => condA R k a ^ 2

/-- The `C`-conditional energy is the joint energy of that function. -/
lemma energyC_as_joint (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * condC R k c ^ 2 = energyC R k := by
  simpa [energyC] using sum_mass_right R fun c => condC R k c ^ 2

/-- One row of the joint pairing reproduces the conditional expectation. -/
lemma row_inner (R : PairRef A C) (k : A → C → ℝ) (a : A) :
    ∑ c, mass R a c * k a c = R.margA a * condA R k a := by
  unfold mass condA
  have hterm : ∀ c, R.margA a * R.margC c * R.ratio a c * k a c =
      R.margA a * (R.margC c * R.ratio a c * k a c) := fun c => by ring
  simp_rw [hterm, ← mul_sum]

/-- One column of the joint pairing reproduces the conditional expectation. -/
lemma col_inner (R : PairRef A C) (k : A → C → ℝ) (c : C) :
    ∑ a, mass R a c * k a c = R.margC c * condC R k c := by
  unfold mass condC
  have hterm : ∀ a, R.margA a * R.margC c * R.ratio a c * k a c =
      R.margC c * (R.margA a * R.ratio a c * k a c) := fun a => by ring
  simp_rw [hterm, ← mul_sum]

/-- Pairing `k` with its `A`-conditional expectation returns that energy. -/
lemma inner_condA (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * k a c * condA R k a = energyA R k := by
  unfold energyA
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, row_inner]
  ring

/-- Pairing `k` with its `C`-conditional expectation returns that energy. -/
lemma inner_condC (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * k a c * condC R k c = energyC R k := by
  rw [sum_comm]
  unfold energyC
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul, col_inner]
  ring

/-- The `A`-conditional expectation has the same mean as `k`. -/
lemma mean_condA (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * condA R k a = ∑ a, ∑ c, mass R a c * k a c := by
  refine sum_congr rfl fun a _ => ?_
  have hpull : ∑ c, mass R a c * condA R k a =
      (∑ c, mass R a c) * condA R k a := by
    rw [← sum_mul]
  have hmass : ∑ c, mass R a c = R.margA a := by
    have hterm : ∀ c, mass R a c = R.margA a * (R.margC c * R.ratio a c) := by
      intro c
      unfold mass
      ring
    simp_rw [hterm, ← mul_sum, sum_margC_ratio, mul_one]
  rw [hpull, hmass, ← row_inner]

/-- The `C`-conditional expectation has the same mean as `k`. -/
lemma mean_condC (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * condC R k c = ∑ a, ∑ c, mass R a c * k a c := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have hpull : ∑ a, mass R a c * condC R k c =
      (∑ a, mass R a c) * condC R k c := by
    rw [← sum_mul]
  have hmass : ∑ a, mass R a c = R.margC c := by
    have hterm : ∀ a, mass R a c = R.margC c * (R.margA a * R.ratio a c) := by
      intro a
      unfold mass
      ring
    simp_rw [hterm, ← mul_sum, sum_margA_ratio, mul_one]
  rw [hpull, hmass, ← col_inner]

/-- Total energy is nonnegative. -/
lemma energy_nonneg (R : PairRef A C) (k : A → C → ℝ) : 0 ≤ energy R k := by
  refine sum_nonneg fun a _ => sum_nonneg fun c _ => ?_
  exact mul_nonneg (mass_nonneg R a c) (sq_nonneg _)

/-- The `A`-conditional energy is nonnegative. -/
lemma energyA_nonneg (R : PairRef A C) (k : A → C → ℝ) : 0 ≤ energyA R k := by
  refine sum_nonneg fun a _ => mul_nonneg (R.margA_nonneg a) (sq_nonneg _)

/-- The `C`-conditional energy is nonnegative. -/
lemma energyC_nonneg (R : PairRef A C) (k : A → C → ℝ) : 0 ≤ energyC R k := by
  refine sum_nonneg fun c _ => mul_nonneg (R.margC_nonneg c) (sq_nonneg _)

/-- Expanding the sum of the two conditional expectations. -/
lemma expand_square (R : PairRef A C) (k : A → C → ℝ) :
    ∑ a, ∑ c, mass R a c * (condA R k a + condC R k c) ^ 2 =
      energyA R k + energyC R k +
        2 * ∑ a, ∑ c, mass R a c * condA R k a * condC R k c := by
  have h1 : ∑ a, ∑ c, mass R a c * (condA R k a + condC R k c) ^ 2 =
      ∑ a, ∑ c, (mass R a c * condA R k a ^ 2 + mass R a c * condC R k c ^ 2 +
        2 * (mass R a c * condA R k a * condC R k c)) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    ring
  have h2 : ∑ a, ∑ c, (mass R a c * condA R k a ^ 2 + mass R a c * condC R k c ^ 2 +
        2 * (mass R a c * condA R k a * condC R k c)) =
      ∑ a, ∑ c, mass R a c * condA R k a ^ 2 +
        ∑ a, ∑ c, mass R a c * condC R k c ^ 2 +
        ∑ a, ∑ c, 2 * (mass R a c * condA R k a * condC R k c) := by
    simp_rw [sum_add_distrib]
  have h3 : ∑ a, ∑ c, 2 * (mass R a c * condA R k a * condC R k c) =
      2 * ∑ a, ∑ c, mass R a c * condA R k a * condC R k c := by
    simp_rw [← mul_sum]
  rw [h1, h2, energyA_as_joint, energyC_as_joint, h3]

/-- Mean-zero observables obey the sharp conditional-energy inequality. -/
theorem conditionalEnergy_le (R : PairRef A C) (k : A → C → ℝ)
    (hk : ∑ a, ∑ c, mass R a c * k a c = 0) :
    energyA R k + energyC R k ≤ (1 + R.defect) * energy R k := by
  have heA := energyA_nonneg R k
  have heC := energyC_nonneg R k
  have he := energy_nonneg R k
  have hmeanA : ∑ a, ∑ c, mass R a c * condA R k a = 0 := by rw [mean_condA, hk]
  have hmeanC : ∑ a, ∑ c, mass R a c * condC R k c = 0 := by rw [mean_condC, hk]
  have hcorr := correlation_sq R (condA R k) (condC R k) hmeanA hmeanC
  rw [energyA_as_joint, energyC_as_joint] at hcorr
  let cross : ℝ := ∑ a, ∑ c, mass R a c * condA R k a * condC R k c
  let s : ℝ := energyA R k + energyC R k
  have hsdef : s = energyA R k + energyC R k := rfl
  have hcrossdef : cross = ∑ a, ∑ c, mass R a c * condA R k a * condC R k c := rfl
  have hAM : 4 * energyA R k * energyC R k ≤ s ^ 2 := by
    nlinarith [sq_nonneg (energyA R k - energyC R k), hsdef]
  have hfour : (2 * cross) ^ 2 ≤ (R.defect * s) ^ 2 := by
    calc
      (2 * cross) ^ 2 = 4 * cross ^ 2 := by ring
      _ ≤ 4 * (R.defect ^ 2 * energyA R k * energyC R k) := by
          rw [hcrossdef]
          exact mul_le_mul_of_nonneg_left hcorr (by norm_num : (0 : ℝ) ≤ 4)
      _ = R.defect ^ 2 * (4 * energyA R k * energyC R k) := by ring
      _ ≤ R.defect ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_left hAM (sq_nonneg _)
      _ = (R.defect * s) ^ 2 := by ring
  have hcross_le : 2 * cross ≤ R.defect * s := by
    have habs : |2 * cross| ≤ |R.defect * s| := sq_le_sq.mp hfour
    have hds : 0 ≤ R.defect * s := mul_nonneg R.defect_nonneg (add_nonneg heA heC)
    have habs' : |2 * cross| ≤ R.defect * s := by rwa [abs_of_nonneg hds] at habs
    exact (le_abs_self _).trans habs'
  have hsplit : ∑ a, ∑ c, mass R a c * k a c * (condA R k a + condC R k c) =
      ∑ a, ∑ c, (mass R a c * k a c * condA R k a +
        mass R a c * k a c * condC R k c) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    ring
  have hsplit2 : ∑ a, ∑ c, (mass R a c * k a c * condA R k a +
        mass R a c * k a c * condC R k c) =
      ∑ a, ∑ c, mass R a c * k a c * condA R k a +
        ∑ a, ∑ c, mass R a c * k a c * condC R k c := by
    simp_rw [sum_add_distrib]
  have hinner : ∑ a, ∑ c, mass R a c * k a c * (condA R k a + condC R k c) = s := by
    rw [hsplit, hsplit2, inner_condA, inner_condC, hsdef]
  have hQ : ∑ a, ∑ c, mass R a c * (condA R k a + condC R k c) ^ 2 =
      s + 2 * cross := by
    rw [expand_square, hsdef, hcrossdef]
  have hcs := mass_inner_sq R k fun a c => condA R k a + condC R k c
  have hcs' : s ^ 2 ≤ energy R k * (s + 2 * cross) := by
    calc
      s ^ 2 = (∑ a, ∑ c, mass R a c * k a c * (condA R k a + condC R k c)) ^ 2 := by
          rw [hinner]
      _ ≤ (∑ a, ∑ c, mass R a c * k a c ^ 2) *
            ∑ a, ∑ c, mass R a c * (condA R k a + condC R k c) ^ 2 := hcs
      _ = energy R k * (s + 2 * cross) := by rw [hQ]; rfl
  have hQle : s + 2 * cross ≤ (1 + R.defect) * s := by
    linarith [hcross_le]
  by_cases hs0 : s = 0
  · rw [← hsdef, hs0]
    exact mul_nonneg (add_nonneg zero_le_one R.defect_nonneg) he
  · have hspos : 0 < s :=
      lt_of_le_of_ne (by rw [hsdef]; exact add_nonneg heA heC) (fun h => hs0 h.symm)
    have hmul : s * s ≤ ((1 + R.defect) * energy R k) * s := by
      calc
        s * s ≤ energy R k * (s + 2 * cross) := by simpa [sq] using hcs'
        _ ≤ energy R k * ((1 + R.defect) * s) :=
            mul_le_mul_of_nonneg_left hQle he
        _ = ((1 + R.defect) * energy R k) * s := by ring
    rw [← hsdef]
    exact le_of_mul_le_mul_of_pos_right hmul hspos

/-- Relative entropy of two positive vectors with the same total mass. -/
lemma kl_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hsum : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, p i * log (p i / q i) := by
  have hterm : ∀ i, p i * log (q i / p i) ≤ q i - p i := by
    intro i
    have hlog : log (q i / p i) ≤ q i / p i - 1 :=
      log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hmul : p i * log (q i / p i) ≤ p i * (q i / p i - 1) :=
      mul_le_mul_of_nonneg_left hlog (hp i).le
    have hcancel : p i * (q i / p i - 1) = q i - p i := by
      calc
        p i * (q i / p i - 1) = p i * (q i / p i) - p i := by ring
        _ = q i - p i := by rw [mul_div_cancel₀ _ (hp i).ne']
    linarith
  have hsumle : ∑ i, p i * log (q i / p i) ≤ ∑ i, (q i - p i) :=
    sum_le_sum fun i _ => hterm i
  have hzero : ∑ i, (q i - p i) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  have hnonpos : ∑ i, p i * log (q i / p i) ≤ 0 := by
    rw [hzero] at hsumle
    exact hsumle
  have hflip : ∑ i, p i * log (p i / q i) = -∑ i, p i * log (q i / p i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hlog : log (p i / q i) = -log (q i / p i) := by
      rw [log_div (hp i).ne' (hq i).ne', log_div (hq i).ne' (hp i).ne']
      ring
    rw [hlog]
    ring
  linarith

/-- On a finite product, joint relative entropy dominates the sum of the two
marginal relative entropies when the reference is a product of positive
vectors. This is the defect-zero case of the commuting comparison. -/
theorem product_factorization (α : A → C → ℝ) (βA : A → ℝ) (βC : C → ℝ)
    (hα : ∀ a c, 0 < α a c) (hβA : ∀ a, 0 < βA a) (hβC : ∀ c, 0 < βC c)
    (hmA : ∀ a, 0 < ∑ c, α a c) (hmC : ∀ c, 0 < ∑ a, α a c)
    (hsumα : ∑ a, ∑ c, α a c = 1) :
    ∑ a, (∑ c, α a c) * log ((∑ c, α a c) / βA a) +
        ∑ c, (∑ a, α a c) * log ((∑ a, α a c) / βC c) ≤
      ∑ a, ∑ c, α a c * log (α a c / (βA a * βC c)) := by
  let mA : A → ℝ := fun a => ∑ c, α a c
  let mC : C → ℝ := fun c => ∑ a, α a c
  have hmApos : ∀ a, 0 < mA a := hmA
  have hmCpos : ∀ c, 0 < mC c := hmC
  have hsummA : ∑ a, mA a = 1 := by simpa [mA] using hsumα
  have hsummC : ∑ c, mC c = 1 := by
    unfold mC
    rw [sum_comm]
    exact hsumα
  have hprod : ∑ a, ∑ c, mA a * mC c = 1 := by
    rw [sum_separated, hsummA, hsummC, one_mul]
  have hsumαp : ∑ p : A × C, α p.1 p.2 = 1 := by
    rw [sum_pair (fun a c => α a c)]; exact hsumα
  have hsumq : ∑ p : A × C, mA p.1 * mC p.2 = 1 := by
    rw [sum_pair (fun a c => mA a * mC c)]; exact hprod
  have hkl0 := kl_nonneg (fun p : A × C => α p.1 p.2) (fun p => mA p.1 * mC p.2)
    (fun p => hα p.1 p.2) (fun p => mul_pos (hmApos p.1) (hmCpos p.2))
    (hsumαp.trans hsumq.symm)
  have hkl : 0 ≤ ∑ a, ∑ c, α a c * log (α a c / (mA a * mC c)) := by
    rw [← sum_pair]
    exact hkl0
  have hlog : ∀ a c, log (α a c / (βA a * βC c)) =
      log (α a c / (mA a * mC c)) + log (mA a / βA a) + log (mC c / βC c) := by
    intro a c
    have harg : α a c / (βA a * βC c) =
        α a c / (mA a * mC c) * (mA a / βA a) * (mC c / βC c) := by
      have hmA0 : mA a ≠ 0 := (hmApos a).ne'
      have hmC0 : mC c ≠ 0 := (hmCpos c).ne'
      calc
        α a c / (βA a * βC c)
            = (α a c / (mA a * mC c) * (mA a * mC c)) / (βA a * βC c) := by
              conv_lhs => rw [← div_mul_cancel₀ (α a c) (mul_ne_zero hmA0 hmC0)]
        _ = α a c / (mA a * mC c) * ((mA a * mC c) / (βA a * βC c)) := by
              conv_lhs => rw [← mul_div_assoc']
        _ = α a c / (mA a * mC c) * ((mA a / βA a) * (mC c / βC c)) := by
              conv_lhs => rw [← div_mul_div_comm]
        _ = α a c / (mA a * mC c) * (mA a / βA a) * (mC c / βC c) := by ring
    have h1 : α a c / (mA a * mC c) ≠ 0 :=
      div_ne_zero (hα a c).ne' (mul_ne_zero (hmApos a).ne' (hmCpos c).ne')
    have h2 : mA a / βA a ≠ 0 := div_ne_zero (hmApos a).ne' (hβA a).ne'
    have h3 : mC c / βC c ≠ 0 := div_ne_zero (hmCpos c).ne' (hβC c).ne'
    rw [harg, log_mul (mul_ne_zero h1 h2) h3, log_mul h1 h2]
  have hpullA : ∑ a, mA a * log (mA a / βA a) =
      ∑ a, ∑ c, α a c * log (mA a / βA a) := by
    refine sum_congr rfl fun a _ => ?_
    rw [show mA a = ∑ c, α a c from rfl, ← sum_mul]
  have hpullC : ∑ c, mC c * log (mC c / βC c) =
      ∑ a, ∑ c, α a c * log (mC c / βC c) := by
    have hinner : ∑ c, mC c * log (mC c / βC c) =
        ∑ c, ∑ a, α a c * log (mC c / βC c) := by
      refine sum_congr rfl fun c _ => ?_
      rw [show mC c = ∑ a, α a c from rfl, ← sum_mul]
    rw [hinner, sum_comm]
  have hJ : ∑ a, ∑ c, α a c * log (α a c / (βA a * βC c)) =
      ∑ a, ∑ c, α a c * log (α a c / (mA a * mC c)) +
        ∑ a, ∑ c, α a c * log (mA a / βA a) +
        ∑ a, ∑ c, α a c * log (mC c / βC c) := by
    have hterm : ∀ a c, α a c * log (α a c / (βA a * βC c)) =
        α a c * log (α a c / (mA a * mC c)) +
          (α a c * log (mA a / βA a) + α a c * log (mC c / βC c)) := by
      intro a c
      rw [hlog a c]
      ring
    simp_rw [hterm, sum_add_distrib]
    ring
  linarith [hkl, hpullA, hpullC, hJ]

end Qatlib.Concepts.FiniteProb.RelativeEntropy
