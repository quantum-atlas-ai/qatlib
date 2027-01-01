/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Alternating
public import Qatlib.Papers.BndErrSearch03.MainResults.AndOrAsymptotic

@[expose] public section

/-!
# Fixed depth and the two-level OR-AND example

These specializations of [HoyerMoscaDeWolf2003, p. 8] bound calls
of the same circuits whose correctness is proved. The family version
allows arbitrary leaf counts at successive indices, so no existence
condition is needed at size zero.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L I : Type}

/-- With d+1 levels, the cost is bounded by a common constant times
320000^d √N. Both constants are independent of d and N. -/
theorem positive_depth [Fintype L] [DecidableEq L] {d N : ℕ} {p : Bool}
    {f : (L → Bool) → Bool} (h : Alternating L (d+1) N p f) :
    ∃ A : TreeAlgorithm L, A.computes f ∧
      (A.calls : ℝ) ≤ 640000 * budget ^ d * Real.sqrt N := by
  obtain ⟨A, ha, hc⟩ := and_or_tree h
  refine ⟨A, ha, hc.trans_eq ?_⟩
  rw [pow_succ]
  unfold budget
  ring

/-- For any family of fixed-depth alternating trees on N(k) variables,
the actual standard query counts are O(√N(k)) with bounded error. -/
theorem fixed_depth {d : ℕ} (N : ℕ → ℕ) (p : ℕ → Bool)
    (f : ∀ k, (Fin (N k) → Bool) → Bool)
    (h : ∀ k, Alternating (Fin (N k)) d (N k) (p k) (f k)) :
    ∃ A : ∀ k, TreeAlgorithm (Fin (N k)), (∀ k, (A k).computes (f k)) ∧
      Asymptotics.IsBigO Filter.atTop (fun k => ((A k).calls : ℝ))
        (fun k => Real.sqrt (N k)) := by
  choose A ha hc using fun k => and_or_tree (h k)
  refine ⟨A, ha, Asymptotics.IsBigO.of_bound (2 * budget ^ d)
    (Filter.Eventually.of_forall fun k => ?_)⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hc k

/-- The balanced two-level example takes the OR of the AND values of its rows. -/
def rowSearch (n : ℕ) (x : Fin n × Fin n → Bool) : Bool :=
  decide (∃ i, ∀ j, x (i,j) = true)

/-- The two-level example is evaluated in linearly many standard bit
queries in its side length, hence square-root many in the number of entries. -/
theorem two_levels {n : ℕ} (hn : 0 < n) :
    ∃ A : TreeAlgorithm (Fin n × Fin n), A.computes (rowSearch n) ∧
      (A.calls : ℝ) ≤ 2 * budget ^ 2 * n := by
  let val (i j : Fin n) (x : Fin n × Fin n → Bool) := x (i,j)
  let row (i : Fin n) := Evaluator.aggregate false (val i)
  have hv (i j : Fin n) : Alternating (Fin n × Fin n) 0 1 true (val i j) :=
    .leaf (i,j) true
  have hr (i : Fin n) : Alternating (Fin n × Fin n) 1 n false (row i) := by
    simpa only [mul_one] using Alternating.node false hn (val i) (hv i)
  have he : Evaluator.aggregate true row = rowSearch n := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [Evaluator.aggregate_or, row, Evaluator.aggregate_and, val, rowSearch]
  have ht := Alternating.node true hn row hr
  rw [he] at ht
  obtain ⟨A, ha, hc⟩ := and_or_tree ht
  refine ⟨A,ha,hc.trans_eq ?_⟩
  rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]

end Qatlib.Papers.BndErrSearch03.MainResults.Search
