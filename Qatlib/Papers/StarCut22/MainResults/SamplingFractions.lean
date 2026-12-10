/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The expected marked fraction in a sample of bounded size

Proposition 4.5 of [ApersEtAl22] concerns a fixed neighborhood sampled
independently with constant probability. Conditional on an admissible
sample size, every neighbor contributes the same expected share. The
finite-sum proof also works for other laws whose mass depends only on
the subset cardinality.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def expectedShare (w : ℕ → ℝ) (i : I) : ℝ :=
  ∑ S : Finset I, if i ∈ S then w S.card / S.card else 0

private theorem share_fixed (w : ℕ → ℝ) (i j : I) :
    expectedShare w i = expectedShare w j := by
  unfold expectedShare
  let e : I ≃ I := Equiv.swap i j
  let f (S : Finset I) : ℝ := if j ∈ S then w S.card / S.card else 0
  change (∑ S : Finset I, if i ∈ S then w S.card / S.card else 0) = ∑ S, f S
  rw [← Equiv.sum_comp e.finsetCongr f]
  apply Finset.sum_congr rfl
  intro S _
  have hj : j ∈ S.map e.toEmbedding ↔ i ∈ S := by
    rw [← show e i = j by simp [e]]
    exact Finset.mem_map' e.toEmbedding
  simp only [f, Equiv.finsetCongr_apply, hj, Finset.card_map]

private theorem marked_sum (w : ℕ → ℝ) (U : Finset I) :
    (∑ i ∈ U, expectedShare w i) =
      ∑ S : Finset I, w S.card / S.card * (U ∩ S).card := by
  unfold expectedShare
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  have hfilter : U.filter (· ∈ S) = U ∩ S := by ext i; simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For cardinality-dependent subset weights supported off the empty set,
the marked-fraction sum times the population size equals the total
weight times the number of marked sites. -/
theorem weighted_marked_fraction (w : ℕ → ℝ) (hzero : w 0 = 0) (U : Finset I) :
    (Fintype.card I : ℝ) * (∑ S : Finset I, w S.card / S.card * (U ∩ S).card) =
      (U.card : ℝ) * ∑ S : Finset I, w S.card := by
  have hall : (∑ i : I, expectedShare w i) = ∑ S : Finset I, w S.card := by
    rw [marked_sum]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Finset.univ_inter]
    by_cases h : S.card = 0
    · rw [h, hzero]
      simp
    · exact div_mul_cancel₀ _ (by exact_mod_cast h)
  cases isEmpty_or_nonempty I with
  | inl h => simp [Finset.eq_empty_of_isEmpty U]
  | inr h =>
    obtain ⟨i⟩ := h
    have constant_sum (T : Finset I) :
        (∑ j ∈ T, expectedShare w j) = (T.card : ℝ) * expectedShare w i := by
      calc
        _ = ∑ _ ∈ T, expectedShare w i :=
          Finset.sum_congr rfl (fun j _ => share_fixed w j i)
        _ = _ := by simp [nsmul_eq_mul]
    rw [← marked_sum, ← hall, constant_sum, constant_sum]
    simp only [Finset.card_univ]
    ac_rfl

/-- Formula (7) for the independent Bernoulli sample conditioned to have a
size in the positive interval `[lo, hi]`. The conditional law is defined
when the event has nonzero mass. -/
theorem bernoulli_marked_fraction (p : ℝ) (lo hi : ℕ) (hlo : 0 < lo) (U : Finset I)
    (hI : 0 < Fintype.card I) :
    let w := fun k : ℕ => if lo ≤ k ∧ k ≤ hi then p ^ k * (1 - p) ^ (Fintype.card I - k) else 0
    (∑ S : Finset I, w S.card) ≠ 0 →
    (∑ S : Finset I, w S.card / S.card * (U ∩ S).card) / (∑ S : Finset I, w S.card) =
      (U.card : ℝ) / Fintype.card I := by
  dsimp only
  intro hmass
  apply (div_eq_div_iff hmass (by exact_mod_cast hI.ne')).mpr
  rw [mul_comm _ (Fintype.card I : ℝ)]
  refine weighted_marked_fraction
    (fun k => if lo ≤ k ∧ k ≤ hi then p ^ k * (1 - p) ^ (Fintype.card I - k) else 0) ?_ U
  exact ite_eq_right (fun h => Nat.not_le_of_lt hlo h.1)

end Qatlib.Papers.StarCut22.MainResults
