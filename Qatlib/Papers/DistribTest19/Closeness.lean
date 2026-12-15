/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Sampling.DistribAccess.Access
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closeness and independence promises

[GilyenLi2019DistribTesting], Definitions 5–6, Theorems 14–15 and
Corollaries 17–18. This file proves the finite norm comparison and the
product-marginal reduction. It uses the full Schatten norms for quantum
inputs and does not implement amplitude estimation or a tester.
-/

@[expose] public section

namespace Qatlib.Papers.DistribTest19.Closeness

open Qatlib.Concepts.DistribAccess.Access
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- The full classical L1 distance, in the paper's normalization. -/
noncomputable def l1Distance {ι : Type} [Fintype ι] (p q : Distribution ι) : ℝ :=
  ∑ i, |p.weight i - q.weight i|

/-- The Euclidean distance between two probability mass functions. -/
noncomputable def l2Distance {ι : Type} [Fintype ι] (p q : Distribution ι) : ℝ :=
  Real.sqrt (∑ i, (p.weight i - q.weight i) ^ 2)

/-- The quantum L1 distance in the paper is the full Schatten 1-norm. -/
noncomputable def quantumL1 {n : Nat} (ρ σ : DensityOperator n) : ℝ :=
  SchattenOne (ρ.val - σ.val)

/-- The quantum L2 distance is the Schatten 2-norm. -/
noncomputable def quantumL2 {n : Nat} (ρ σ : DensityOperator n) : ℝ :=
  SchattenTwo (ρ.val - σ.val)

/-- A robust closeness test promises one of the paper's two separated regimes. -/
def RobustPromise (distance ε ν : ℝ) : Prop :=
  distance ≤ (1 - ν) * ε ∨ ε ≤ distance

/-- A positive threshold and gap give disjoint robust test outcomes. -/
theorem robust_regimes_disjoint {distance ε ν : ℝ} (threshold : 0 < ε)
    (gap : 0 < ν) (close : distance ≤ (1 - ν) * ε) :
    ¬ ε ≤ distance := by
  nlinarith [mul_pos gap threshold]

/-- For a valid robustness parameter, the squared-distance thresholds
used by Theorem 15 have strictly positive separation. -/
theorem squared_threshold_gap {ε ν : ℝ} (threshold : 0 < ε) (gap : 0 < ν)
    (gapBound : ν ≤ 1) :
    0 < ε ^ 2 - ((1 - ν) * ε) ^ 2 := by
  have lower : 0 ≤ (1 - ν) * ε :=
    mul_nonneg (sub_nonneg.mpr gapBound) threshold.le
  have strict : (1 - ν) * ε < ε := by
    nlinarith [mul_pos gap threshold]
  nlinarith [mul_pos (sub_pos.mpr strict) (add_pos_of_nonneg_of_pos lower threshold)]

/-- The finite norm comparison behind the classical reduction in
Corollary 17. -/
theorem l1_le_sqrt_card_mul_l2 {ι : Type} [Fintype ι] (p q : Distribution ι) :
    l1Distance p q ≤ Real.sqrt (Fintype.card ι) * l2Distance p q := by
  have hlo : 0 ≤ l1Distance p q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hhi : 0 ≤ Real.sqrt (Fintype.card ι) * l2Distance p q :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hlo hhi).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold l2Distance
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p.weight i - q.weight i))]
  simpa only [l1Distance, Finset.card_univ, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : ι => |p.weight i - q.weight i|))

/-- An L1-far pair is L2-far at the scaled threshold of Corollary 17. -/
theorem l2_far_of_l1_far {ι : Type} [Fintype ι] [Nonempty ι] {p q : Distribution ι}
    {ε : ℝ} (far : ε ≤ l1Distance p q) :
    ε / Real.sqrt (Fintype.card ι) ≤ l2Distance p q := by
  have positive : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  exact (div_le_iff₀ positive).2 ((far.trans (l1_le_sqrt_card_mul_l2 p q)).trans_eq (mul_comm _ _))

/-- The first marginal obtained by summing out the second coordinate. -/
noncomputable def firstMarginal {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution (A × B)) : Distribution A where
  weight a := ∑ b, p.weight (a, b)
  nonnegative _ := Finset.sum_nonneg fun _ _ => p.nonnegative _
  total := by rw [← Fintype.sum_prod_type]; exact p.total

/-- The second marginal obtained by summing out the first coordinate. -/
noncomputable def secondMarginal {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution (A × B)) : Distribution B where
  weight b := ∑ a, p.weight (a, b)
  nonnegative _ := Finset.sum_nonneg fun _ _ => p.nonnegative _
  total := by rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact p.total

/-- Independent coordinates have product probability mass. -/
noncomputable def product {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution A) (q : Distribution B) : Distribution (A × B) where
  weight ab := p.weight ab.1 * q.weight ab.2
  nonnegative ab := mul_nonneg (p.nonnegative ab.1) (q.nonnegative ab.2)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, p.total]

/-- The first marginal of a product recovers its first factor. -/
theorem first_marginal_product {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution A) (q : Distribution B) (a : A) :
    (firstMarginal (product p q)).weight a = p.weight a := by
  simp [firstMarginal, product, ← Finset.mul_sum, q.total]

/-- The second marginal of a product recovers its second factor. -/
theorem second_marginal_product {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution A) (q : Distribution B) (b : B) :
    (secondMarginal (product p q)).weight b = q.weight b := by
  simp [secondMarginal, product, ← Finset.sum_mul, p.total]

/-- A product joint law agrees pointwise with the product of its own marginals. -/
theorem product_iff_own_marginals {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution (A × B)) :
    (∃ (first : Distribution A) (second : Distribution B), p = product first second) ↔
      p = product (firstMarginal p) (secondMarginal p) := by
  constructor
  · rintro ⟨first, second, rfl⟩
    have firstEq : firstMarginal (product first second) = first := by
      ext a
      exact first_marginal_product _ _ a
    have secondEq : secondMarginal (product first second) = second := by
      ext b
      exact second_marginal_product _ _ b
    rw [firstEq, secondEq]
  · intro agrees
    exact ⟨firstMarginal p, secondMarginal p, agrees⟩

/-- A joint law far from all products is far from the product of its own
marginals, the reference input in Corollary 18. -/
theorem far_from_marginal_product {A B : Type} [Fintype A] [Fintype B]
    (p : Distribution (A × B)) {ε : ℝ}
    (far : ∀ first : Distribution A, ∀ second : Distribution B,
      ε ≤ l1Distance p (product first second)) :
    ε ≤ l1Distance p (product (firstMarginal p) (secondMarginal p)) :=
  far (firstMarginal p) (secondMarginal p)

/-- The independence promise yields a robust L2 promise against the product
of the marginals at the threshold from Corollary 17. -/
theorem independence_to_robust_l2 {A B : Type} [Fintype A] [Fintype B]
    [Nonempty (A × B)] (p : Distribution (A × B)) {ε ν : ℝ}
    (threshold : 0 ≤ ε) (gapBound : ν ≤ 1)
    (promise : (∃ (first : Distribution A) (second : Distribution B), p = product first second) ∨
      ∀ first : Distribution A, ∀ second : Distribution B,
        ε ≤ l1Distance p (product first second)) :
    RobustPromise (l2Distance p (product (firstMarginal p) (secondMarginal p)))
      (ε / Real.sqrt (Fintype.card (A × B))) ν := by
  rcases promise with independent | far
  · left
    have equal := (product_iff_own_marginals p).mp independent
    have distance : l2Distance p (product (firstMarginal p) (secondMarginal p)) = 0 := by
      rw [← equal]
      simp [l2Distance]
    rw [distance]
    exact mul_nonneg (sub_nonneg.mpr gapBound) (div_nonneg threshold (Real.sqrt_nonneg _))
  · exact Or.inr (l2_far_of_l1_far (far_from_marginal_product p far))

end Qatlib.Papers.DistribTest19.Closeness
