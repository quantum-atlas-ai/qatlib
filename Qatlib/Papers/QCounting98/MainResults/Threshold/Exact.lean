/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.Readout
public import Qatlib.Papers.QCounting98.MainResults.Threshold.Decision

@[expose] public section

/-!
# From a natural-valued counter to the threshold decision without paying for extra queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.PureStateMath

variable {N t : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.AdaptiveQuery.RawProcess

/-- The probability of returning `k` depends on the full classical record. It sums the
Born mass of all traces with this value, regardless of how many queries they used. -/
def outputMass {I : Type} [Fintype I] [DecidableEq I] (O : Matrix I I ℂ)
    (P : ObservedCircuit I) (ψ : QState I) (f : Readout ℕ) (k : ℕ) : ℝ :=
  eventMass O P ψ (fun os b => decide (f os b = k))

private theorem pair_mass {I : Type} [Fintype I] (ts : List (BranchTrace I))
    (f : Readout ℕ) {a b : ℕ} (hne : a ≠ b) :
    ((ts.filter (fun u => decide (f u.outcomes u.accepted = a))).map
      (fun u => branchMass u.state)).sum +
    ((ts.filter (fun u => decide (f u.outcomes u.accepted = b))).map
      (fun u => branchMass u.state)).sum ≤
    (ts.map (fun u => branchMass u.state)).sum := by
  induction ts with
  | nil => simp
  | cons u ts ih =>
    have hm : 0 ≤ branchMass u.state := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases ha : f u.outcomes u.accepted = a
    · simp only [List.filter_cons, ha, decide_true, decide_eq_false hne,
        Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons]
      linarith
    by_cases hb : f u.outcomes u.accepted = b
    · simp only [List.filter_cons, hb, decide_true, decide_eq_false (Ne.symm hne),
        Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons]
      linarith
    simp only [List.filter_cons, decide_eq_false ha, decide_eq_false hb,
      Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
    linarith

/-- Two distinct count answers cannot occur on the same terminal history. -/
theorem output_exclusive (x : Fin N → Bool) (P : ObservedCircuit ((Fin N × Bool) × W))
    (ψ : QState ((Fin N × Bool) × W)) (hP : observedWellFormed P) (hψ : Normalized ψ)
    (f : Readout ℕ) {a b : ℕ} (hne : a ≠ b) :
    outputMass (workspaceBitOracle x) P ψ f a +
      outputMass (workspaceBitOracle x) P ψ f b ≤ 1 := by
  exact (pair_mass (observedTraces (workspaceBitOracle x) P ψ) f hne).trans_eq
    (observedTraces_mass_eq_one _ (workspaceBitOracle_unitary x) P hP hψ)

/-- Any finite observed counter correct with probability at least two thirds on two
adjacent weights has a hard input at the smaller weight. When the input promise is `t ≤ N/2`,
both adjacent weights must belong to that promise to invoke the correctness hypothesis. -/
theorem exact_expected (ht : t < N) (hle : 2 * t ≤ N)
    (P : ObservedCircuit ((Fin N × Bool) × W)) (ψ : QState ((Fin N × Bool) × W))
    (hP : observedWellFormed P) (hψ : Normalized ψ) (f : Readout ℕ)
    (he : ∀ x, countOnes x = t ∨ countOnes x = t + 1 →
      2 / 3 ≤ outputMass (workspaceBitOracle x) P ψ f (countOnes x)) :
    ∃ x, countOnes x = t ∧ Real.sqrt ((N : ℝ) * (t + 1 : ℕ)) ≤
      4800 * expectedObservedQueries (workspaceBitOracle x) P ψ := by
  let hit : Readout Bool := fun os b => decide (f os b = t)
  have hy : ∀ x, countOnes x = t →
      2 / 3 ≤ observedAcceptance (workspaceBitOracle x) (postprocess P hit) ψ := by
    intro x hx
    have h := he x (Or.inl hx)
    rw [hx] at h
    rw [postprocess_event]
    exact h
  have hn : ∀ x, countOnes x = t + 1 →
      observedAcceptance (workspaceBitOracle x) (postprocess P hit) ψ ≤ 1 / 3 := by
    intro x hx
    rw [postprocess_event]
    change outputMass (workspaceBitOracle x) P ψ f t ≤ 1 / 3
    have h := he x (Or.inr hx)
    rw [hx] at h
    linarith [output_exclusive x P ψ hP hψ f (Nat.ne_of_lt (Nat.lt_succ_self t))]
  obtain ⟨x, hx, hc⟩ := hard_input ht hle (postprocess P hit) ψ
    (postprocess_well_formed P hit hP) hψ hy hn
  rw [postprocess_cost] at hc
  exact ⟨x, hx, hc⟩

end Qatlib.Papers.QCounting98.MainResults.Threshold
