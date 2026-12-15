/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# The time-ordered midpoint circuit word

[DiscreteClock22], Eq. (124) samples each Hamiltonian coefficient at the
center of the step. The circuit applies the half-step exponentials in
forward and reverse order, so the word is palindromic.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The palindrome of half-step matrix exponential instructions for the
Hamiltonian terms in Eq. (124). These are Hamiltonian-evolution instructions. -/
noncomputable def midpointWord {L : ℕ} (H : Fin L → Matrix I I ℂ)
    (c : Fin L → ℝ → ℝ) (t τ : ℝ) : Circuit I :=
  let word := List.ofFn (fun a : Fin L =>
    Step.gate (HamiltonianEvolution (H a) (c a (t + τ / 2) * τ / 2)))
  word ++ word.reverse

/-- Every midpoint step is unitary for Hermitian Hamiltonian terms. The word
has exactly two half-step evolution instructions per term. -/
theorem midpoint_gates {L : ℕ} (H : Fin L → Matrix I I ℂ)
    (hH : ∀ i, (H i).IsHermitian) (c : Fin L → ℝ → ℝ) (t τ : ℝ) :
    IsUnitaryCircuit (midpointWord H c t τ) ∧ GateCount (midpointWord H c t τ) = 2 * L := by
  let evolution := fun a : Fin L => HamiltonianEvolution (H a) (c a (t + τ / 2) * τ / 2)
  have hword (schedule : List (Fin L)) :
      IsUnitaryCircuit (schedule.map (fun a => Step.gate (evolution a))) ∧
        GateCount (schedule.map (fun a => Step.gate (evolution a))) = schedule.length := by
    induction schedule with
    | nil => simp
    | cons a tail ih =>
      simp only [List.map_cons, isUnitaryCircuit_gate, gateCount_gate, List.length_cons, ih.1, ih.2,
        and_true]
      exact hamiltonianEvolution_unitary (hH a) _
  let idx := List.ofFn (fun a : Fin L => a)
  have hlist : midpointWord H c t τ =
      (idx.map (fun a => Step.gate (evolution a))) ++
        idx.reverse.map (fun a => Step.gate (evolution a)) := by
    simp only [midpointWord, idx, evolution, List.map_ofFn, List.map_reverse, Function.comp_def]
  rw [hlist, isUnitaryCircuit_append, gateCount_append]
  refine ⟨⟨(hword idx).1, (hword idx.reverse).1⟩, ?_⟩
  rw [(hword idx).2, (hword idx.reverse).2, List.length_reverse]
  simp [idx, two_mul]

end Qatlib.Papers.DiscreteClock22.MainResults
