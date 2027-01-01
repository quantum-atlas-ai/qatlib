/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.Observed
public import Qatlib.Papers.QCounting98.MainResults.Optimality
public import Qatlib.Concepts.Query.Oracles.AdaptiveQuery.RawProcess.ObservedCircuitLaws

@[expose] public section

/-!
# The threshold-decision lower bound from the closing paragraph of §4
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.PureStateMath

variable {N t : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Finset
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Papers.QCounting98.MainResults.Optimality

/-- The lower bound is attained as a worst-input lower bound on weight `t` alone.
No time guarantee on the `t + 1` layer or correctness outside the two layers is assumed. -/
theorem hard_input (ht : t < N) (hle : 2 * t ≤ N)
    (P : ObservedCircuit ((Fin N × Bool) × W)) (ψ : QState ((Fin N × Bool) × W))
    (hP : observedWellFormed P) (hψ : Normalized ψ)
    (hyes : ∀ x, countOnes x = t →
      2 / 3 ≤ observedAcceptance (workspaceBitOracle x) P ψ)
    (hno : ∀ x, countOnes x = t + 1 →
      observedAcceptance (workspaceBitOracle x) P ψ ≤ 1 / 3) :
    ∃ x, countOnes x = t ∧ Real.sqrt ((N : ℝ) * (t + 1 : ℕ)) ≤
      4800 * expectedObservedQueries (workspaceBitOracle x) P ψ := by
  obtain ⟨p, _, hp⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin N))) (n := t) (by simpa using ht.le)
  let S := univ.filter (fun x : Fin N → Bool => countOnes x = t)
  have hs : S.Nonempty := by
    refine ⟨boundaryInput t p p, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [boundary_count, promiseIndex, ite_eq_left (Or.inl hp), hp]
  obtain ⟨x, hx, hm⟩ := S.exists_max_image
    (fun y => expectedObservedQueries (workspaceBitOracle y) P ψ) hs
  refine ⟨x, (mem_filter.mp hx).2, ?_⟩
  have hb := one_sided_expected ht P ψ hP hψ hyes hno
    (expectedObservedQueries_nonneg (workspaceBitOracle x) P ψ)
    (fun y hy => hm y (mem_filter.mpr ⟨mem_univ _, hy⟩))
  linarith [source_scale hle]

/-- A bounded-error decision tree for the total threshold function costs
`Ω(√(Nt))` queries even in expectation on its worst input of weight `t`. -/
theorem threshold_expected (ht : t < N) (hle : 2 * t ≤ N)
    (P : ObservedCircuit ((Fin N × Bool) × W)) (ψ : QState ((Fin N × Bool) × W))
    (hP : observedWellFormed P) (hψ : Normalized ψ)
    (he : ∀ x, |observedAcceptance (workspaceBitOracle x) P ψ -
      (if thresholdDecision N t x then (1 : ℝ) else 0)| ≤ 1 / 3) :
    ∃ x, countOnes x = t ∧ Real.sqrt ((N : ℝ) * t) ≤
      4800 * expectedObservedQueries (workspaceBitOracle x) P ψ := by
  have decide_le (x : Fin N → Bool) :
      thresholdDecision N t x = decide (countOnes x ≤ t) := rfl
  have hy : ∀ x, countOnes x = t →
      2 / 3 ≤ observedAcceptance (workspaceBitOracle x) P ψ := by
    intro x hx
    have h := he x
    simp only [decide_le, hx, le_refl, decide_true, ite_true] at h
    linarith [(abs_le.mp h).1]
  have hn : ∀ x, countOnes x = t + 1 →
      observedAcceptance (workspaceBitOracle x) P ψ ≤ 1 / 3 := by
    intro x hx
    have h := he x
    simp [decide_le, hx] at h
    simpa only [one_div] using (abs_le.mp h).2
  obtain ⟨x, hx, hc⟩ := hard_input ht hle P ψ hP hψ hy hn
  exact ⟨x, hx, le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_succ t)) (Nat.cast_nonneg N))) hc⟩

/-- The same quantitative lower bound holds for the structural query depth. -/
theorem threshold_depth (ht : t < N) (hle : 2 * t ≤ N)
    (P : ObservedCircuit ((Fin N × Bool) × W)) (ψ : QState ((Fin N × Bool) × W))
    (hP : observedWellFormed P) (hψ : Normalized ψ)
    (he : ∀ x, |observedAcceptance (workspaceBitOracle x) P ψ -
      (if thresholdDecision N t x then (1 : ℝ) else 0)| ≤ 1 / 3) :
    Real.sqrt ((N : ℝ) * t) ≤ 4800 * observedQueryDepth P := by
  obtain ⟨x, _, h⟩ := threshold_expected ht hle P ψ hP hψ he
  rw [observedQueryDepth_eq_budget]
  exact h.trans (mul_le_mul_of_nonneg_left
    (expectedObservedQueries_le_structural (workspaceBitOracle x) (workspaceBitOracle_unitary _)
      P hP hψ) (by norm_num))

end Qatlib.Papers.QCounting98.MainResults.Threshold
