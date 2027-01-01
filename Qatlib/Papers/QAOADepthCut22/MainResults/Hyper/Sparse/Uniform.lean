/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Clusters
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Finite uniform sampling of signed tuple data

The uniform law on all tuples includes repeated sites within one tuple.
The probability calculations keep these repetitions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

/-- Real indicator for a proposition, independent of decidability data. -/
def flag (P : Prop) : ℝ := if P then 1 else 0

/-- Indicators vanish exactly off the event. -/
theorem flag_zero {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h

/-- Indicators equal one on the event. -/
theorem flag_one {P : Prop} (h : P) : flag P = 1 := ite_eq_left h

/-- Indicators are nonnegative. -/
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by
  unfold flag
  split <;> simp

variable {ι V : Type} [Fintype ι] [Fintype V]

/-- Probability in a finite uniform sample space. -/
def chance (P : ι → Prop) := 𝔼 i, flag (P i)

/-- Uniform event probabilities are nonnegative. -/
theorem chance_nonneg (P : ι → Prop) : 0 ≤ chance P :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

/-- Bounding the expectation of a nonnegative majorant bounds the
probability of the corresponding event. -/
theorem markov (P : ι → Prop) (f : ι → ℝ) {r : ℝ}
    (hn : ∀ i, 0 ≤ f i) (h : ∀ i, P i → r ≤ f i) :
    r * chance P ≤ 𝔼 i, f i := by
  rw [chance,Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => ?_
  by_cases hi : P i
  · rw [flag_one hi,mul_one]
    exact h i hi
  · rw [flag_zero hi,mul_zero]
    exact hn i

variable [DecidableEq ι]

/-- Independence of all coordinates under the uniform function law. -/
theorem product (f : ι → V → ℝ) :
    (𝔼 x : ι → V, ∏ i, f i (x i)) = ∏ i, 𝔼 v, f i v := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.prod_sum]

/-- Product factorization also holds on any fixed subset of coordinates. -/
theorem subproduct [Nonempty V] (S : Finset ι) (f : ι → V → ℝ) :
    (𝔼 x : ι → V, ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, 𝔼 v, f i v := by
  let g (i : ι) (v : V) := if i ∈ S then f i v else 1
  have h (x : ι → V) : (∏ i, g i (x i)) = ∏ i ∈ S, f i (x i) := by
    simp only [g,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [← h]
  rw [product]
  have he (i : ι) : (𝔼 v, g i v) = if i ∈ S then 𝔼 v, f i v else 1 := by
    by_cases hi : i ∈ S <;> simp [g,hi]
  simp only [he,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
