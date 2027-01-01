/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.FiftyTwo
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.RecursiveSearch.PhaseReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison queries and exact readout for the certified circuit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Insertion

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k j : ℕ}


variable [NeZero n]

/-- Choose the opposite representative of each gap to agree with the
sign convention of the doubled comparison oracle. -/
def shift (t : Fin n) : Fin (2*n) := ⟨t.val+n, by omega⟩

theorem answer (t : Fin n) : ospFun n (shift t) = t := by
  apply Fin.ext
  simp [shift, ospFun, Nat.mod_eq_of_lt t.isLt]

theorem signs (t : Fin n) (i : Fin (2*n)) :
    ospBit n (shift t) i = decide (i.val < t.val ∨ n+t.val ≤ i.val) := by
  rw [ospBit, decide_eq_decide]
  simp only [shift, Nat.cast_add]
  by_cases h : n+t.val ≤ i.val
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem same_oracle (t : Fin n) :
    comparisonPhase (NeZero.pos n) (fun i => decide (i < t)) =
    PhaseOracle (ospBit n (shift t)) := by
  unfold comparisonPhase PhaseOracle
  congr 1
  funext i
  simp only [signedComparison, signs, decide_eq_true_eq, decide_eq_decide]
  have he : (halfLabel (NeZero.pos n) i < t ↔ i.val < n) ↔
      i.val < t.val ∨ n+t.val ≤ i.val := by
    rw [Fin.lt_def]
    change (i.val % n < t.val ↔ _) ↔ _
    by_cases h : i.val < n
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [he]

theorem same_event (t : Fin n) :
    gapOutcomes (NeZero.pos n) t = tiFoldedEvent n (ospFun n (shift t)) := by
  rw [answer]
  ext i
  simp [gapOutcomes, tiFoldedEvent, halfLabel, Fin.ext_iff]

/-- The comparison instance has a unitary algorithm with a normalized
initial state, exact output and a specified query budget. -/
theorem actual (h : exactTIProgram n k) :
    ∃ A : QueryAlgorithm (Fin (2*n)),
      QueryCount A.circuit = k ∧ GateCount A.circuit = k+1 ∧
      SolvesWithError
        (fun t : Fin n => comparisonPhase (NeZero.pos n) (fun i => decide (i < t)))
        (gapOutcomes (NeZero.pos n)) A.circuit A.start 0 := by
  obtain ⟨p, hu, hq, hg, hm⟩ := laurent_exact_insertion n k h
  refine ⟨⟨_, Ket 0, hu, normalized_ket _⟩, hq, hg, fun t => ?_⟩
  dsimp only
  rw [same_oracle, same_event, sub_zero]
  exact (hm (shift t)).ge

theorem base_exists (h : exactTIProgram n k) :
    ∃ base : ExactThresholdRoutine n, base.queries = k := by
  obtain ⟨A, hq, _, hs⟩ := actual h
  exact ⟨QueryAlgorithm.toThresholdRoutine (NeZero.pos n) A hs, hq⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
