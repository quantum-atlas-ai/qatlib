/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Sampled qDRIFT evolution in the qFLO experiment

[RandDepth24], Section 3 and Fig. 2, run ordinary qDRIFT independently
at several depths, then process the measurement values classically.
Every realized sample word uses one uncontrolled term evolution per
sample on the original state register. A term exponential is the
operation counted here.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.RandDepth24.MainResults

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- A sample history fixes the order of the term exponentials in one shot. -/
noncomputable def sampledWord (K : J → Matrix I I ℂ) (scaledTime : ℝ) (n : ℕ)
    (history : List J) : Circuit I :=
  history.map fun j => Step.gate (HamiltonianEvolution (K j) (scaledTime / n))

/-- A history of length `n` realizes `n` term exponentials on the
input register, with no separate query operations. -/
theorem sampled_word_counts (K : J → Matrix I I ℂ) (scaledTime : ℝ) (n : ℕ) (history : List J)
    (hlen : history.length = n) :
    GateCount (sampledWord K scaledTime n history) = n ∧ QueryCount (sampledWord K scaledTime n history) = 0 := by
  have hc : GateCount (sampledWord K scaledTime n history) = history.length ∧
      QueryCount (sampledWord K scaledTime n history) = 0 := by
    clear hlen
    induction history with
    | nil => exact ⟨rfl, rfl⟩
    | cons j rest ih =>
      simpa only [sampledWord, List.map_cons, List.length_cons, GateCount, QueryCount] using
        And.intro (congrArg (fun t : ℕ => t + 1) ih.1) ih.2
  exact ⟨hc.1.trans hlen, hc.2⟩

/-- Hermitian sampled terms give unitary qDRIFT gates on every realized history. -/
theorem sampled_word_unitary (K : J → Matrix I I ℂ) (scaledTime : ℝ) (n : ℕ) (history : List J)
    (hK : ∀ j, (K j).IsHermitian) : IsUnitaryCircuit (sampledWord K scaledTime n history) := by
  intro U h
  obtain ⟨j, _, he⟩ := List.mem_map.mp h
  cases he
  exact hamiltonianEvolution_unitary (hK j) _

/-- Independent shots add their gate counts, with one count for each
term exponential at each realized node and repetition. -/
theorem repeated_node_gate_count {L D m : ℕ} (K : Fin L → Matrix (Fin D) (Fin D) ℂ)
    (scaledTime : ℝ) (depth samples : Fin m → ℕ)
    (history : ∀ j, Fin (samples j) → List (Fin L))
    (hlen : ∀ j r, (history j r).length = depth j) :
    (∑ j, ∑ r, GateCount (sampledWord K scaledTime (depth j) (history j r))) =
      ∑ j, samples j * depth j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (∑ r, GateCount (sampledWord K scaledTime (depth j) (history j r))) = ∑ _r : Fin (samples j), depth j :=
      Finset.sum_congr rfl fun r _ => (sampled_word_counts K scaledTime (depth j) _ (hlen j r)).1
    _ = samples j * depth j := by simp

end Qatlib.Papers.RandDepth24.MainResults
