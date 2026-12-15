/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.AttainedCost
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.BooleanQueryMinimumBounds

@[expose] public section

/-!
# Block sensitivity and the optimal bounded-error query cost

The proof of Theorem 2 in [AaronsonBenDavidKothariRaoTal2020] uses a quadratic
bound on block sensitivity. The circuit may use any normalized initial state
and an arbitrary finite workspace in the paper's fixed-word query model.
-/

set_option autoImplicit false

open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AdaptiveQuery.RawProcess

namespace Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

/-- A feasible word in the paper's query model bounds the block sensitivity,
with arbitrary finite workspace and input-independent normalized initial state. -/
theorem block_sensitivity_le_of_feasible {n m : ℕ} {f : (Fin n → Bool) → Bool}
    (hm : m ∈ feasibleQueryCounts f) : blockSensitivity f ≤ 16 * m ^ 2 := by
  classical
  obtain ⟨W, wFin, wDec, C, ψ, E, hC, hψ, hsuccess, rfl⟩ := hm
  let _ := wFin
  let _ := wDec
  have : Nonempty W := by
    by_contra hw
    have : IsEmpty W := not_nonempty_iff.mp hw
    simp [Normalized] at hψ
  have hbound (x : Fin n → Bool) :
      |observedAcceptance (workspaceBitOracle x) (circuitEvent C E) ψ -
        (if f x then (1 : ℝ) else 0)| ≤ 1 / 3 := by
    rw [circuitEvent_acceptance]
    let φ := Run (workspaceBitOracle (W := W) x) C ψ
    have hn : Normalized φ := hC.normalized_run (workspaceBitOracle_unitary x) hψ
    have hsum : MeasureProb φ E + MeasureProb φ Eᶜ = 1 := by
      rw [← measureProb_union _ disjoint_compl_right, Finset.union_compl, measureProb_univ hn]
    have hx := hsuccess x
    change 2 / 3 ≤ MeasureProb φ (if f x then E else Eᶜ) at hx
    change |MeasureProb φ E - (if f x then (1 : ℝ) else 0)| ≤ 1 / 3
    have hp := measureProb_nonneg φ E
    have hp' := measureProb_nonneg φ Eᶜ
    cases he : f x <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
      rw [abs_le] <;> constructor <;> linarith
  have h := (adaptiveBlockSensitivityQueryBound n W (circuitEvent C E) ψ f
    (circuitEvent_wellFormed _ _ hC) hψ).1 hbound
  simpa only [circuitEvent_queryDepth] using h

/-- The square of the minimum bounded-error query cost bounds the block sensitivity
of every total Boolean function, including a function on zero coordinates. -/
theorem block_sensitivity_le_optimal_quantum_cost_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    blockSensitivity f ≤ 16 * quantumQueryCost f ^ 2 := by
  cases n with
  | zero =>
    have hc (x : Fin 0 → Bool) : f x = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    rw [constant_blockSensitivity f _ hc]
    exact Nat.zero_le _
  | succ k =>
    apply block_sensitivity_le_of_feasible
    rw [quantumQueryCost_eq_sInf]
    exact Nat.sInf_mem ⟨_, full_reader_cost_feasible (0 : Fin (k+1)) f⟩

end Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
