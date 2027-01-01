/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.BitWord
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.ExactMacroCompilation

@[expose] public section

/-!
# The expected-query lower bound holds on the smaller Hamming layer alone
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.PureStateMath

variable {N t : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Deferred observations preserve the two-layer promise and the query depth exactly. -/
theorem depth (ht : t < N) (P : ObservedCircuit ((Fin N × Bool) × W))
    (ψ : QState ((Fin N × Bool) × W)) (hP : observedWellFormed P) (hψ : Normalized ψ)
    (hyes : ∀ x, countOnes x = t →
      7 / 12 ≤ observedAcceptance (workspaceBitOracle x) P ψ)
    (hno : ∀ x, countOnes x = t + 1 →
      observedAcceptance (workspaceBitOracle x) P ψ ≤ 5 / 12) :
    Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ) ≤ 200 * observedQueryDepth P := by
  obtain ⟨C, hc, hq, _, he⟩ := observed_acceptance_exact_macro_cost P hP
  rw [← hq]
  exact bit_word ht C (deferredObservedInput ψ)
    (adaptiveObservedHistoryEvent P (observedTreeNodes P)) hc (deferredObservedInput_normalized hψ)
    (fun x hx => by rw [he]; exact hyes x hx)
    (fun x hx => by rw [he]; exact hno x hx)

/-- Rejecting at a cutoff preserves soundness at weight `t+1`. Only accepting inputs
need an expected-cost bound in order to control lost successful traces. -/
theorem one_sided_expected (ht : t < N) (P : ObservedCircuit ((Fin N × Bool) × W))
    (ψ : QState ((Fin N × Bool) × W)) (hP : observedWellFormed P) (hψ : Normalized ψ)
    (hyes : ∀ x, countOnes x = t →
      2 / 3 ≤ observedAcceptance (workspaceBitOracle x) P ψ)
    (hno : ∀ x, countOnes x = t + 1 →
      observedAcceptance (workspaceBitOracle x) P ψ ≤ 1 / 3)
    {B : ℝ} (hn : 0 ≤ B)
    (hB : ∀ x, countOnes x = t →
      expectedObservedQueries (workspaceBitOracle x) P ψ ≤ B) :
    Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ) ≤ 2400 * B := by
  let K := ⌊12 * B⌋₊
  let T := truncateObservedQueries P K
  have hk : (K : ℝ) ≤ 12 * B := Nat.floor_le (by positivity)
  have hbound : observedQueryDepth T ≤ K := by
    rw [observedQueryDepth_eq_budget]
    exact observedQueryBudget_truncate_le P K
  have hy : ∀ x, countOnes x = t →
      7 / 12 ≤ observedAcceptance (workspaceBitOracle x) T ψ := by
    intro x hx
    refine le_trans ?_ (observedAcceptance_sub_expected_le_truncate (workspaceBitOracle x) P ψ K)
    have tail : expectedObservedQueries (workspaceBitOracle x) P ψ / (K + 1 : ℕ) ≤ 1 / 12 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [Nat.cast_add, Nat.cast_one]
      have h : 12 * B < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith [hB x hx]
    linarith [hyes x hx]
  have hf : ∀ x, countOnes x = t + 1 →
      observedAcceptance (workspaceBitOracle x) T ψ ≤ 5 / 12 := by
    intro x hx
    exact (observedAcceptance_truncate_le _ _ _ K).trans ((hno x hx).trans (by norm_num))
  have hd := depth ht T ψ (observedWellFormed_truncate P hP K) hψ hy hf
  have hcast : (observedQueryDepth T : ℝ) ≤ K := by exact_mod_cast hbound
  linarith

/-- On the source range, the adjacent-layer product controls `√(N(t+1))` up to a
constant, including the cost of distinguishing zero from one marked address. -/
theorem source_scale (ht : 2 * t ≤ N) :
    Real.sqrt ((N : ℝ) * (t + 1 : ℕ)) ≤
      2 * (Real.sqrt (N - t : ℕ) * Real.sqrt (t + 1 : ℕ)) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num
  exact_mod_cast (by omega : N ≤ 4 * (N - t))

end Qatlib.Papers.QCounting98.MainResults.Threshold
