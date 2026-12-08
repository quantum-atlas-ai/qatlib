/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MinCliffMUB24.SettingMinimum
public import Qatlib.Papers.MinCliffMUB24.HankelRounds

@[expose] public section

/-!
# Exact setting counts and a three-wire round

The examples consume the Pauli response bound at a single qubit and
the first combined round of Algorithm 1 on three wires.
-/

namespace QatlibTests.MinimalCliffordMub

open Qatlib.Papers.MinCliffMUB24.SettingMinimum
open Qatlib.Papers.MinCliffMUB24.HankelRounds

/-- On a single qubit the exact Clifford response requires at least three settings. -/
theorem qubit_needs_three {Setting : Type*} (ensemble : Finset Setting)
    (nonempty : ensemble.Nonempty) (visible : Setting → Finset (PauliWord 1))
    (per_setting : ∀ setting ∈ ensemble, (visible setting).card ≤ 1)
    (response : ∀ label : PauliWord 1, label ≠ identityWord 1 →
      3 * (ensemble.filter (fun setting => label ∈ visible setting)).card = ensemble.card) :
    3 ≤ ensemble.card :=
  pauli_response_minimum 1 (by decide) ensemble nonempty visible per_setting response

/-- S on wire zero and CZ on wires one and two share the first round without overlap. -/
theorem three_wire_first_round :
    let s : PhaseGate 3 := ⟨0, 0, by decide⟩
    let cz : PhaseGate 3 := ⟨1, 2, by decide⟩
    phaseRound s = phaseRound cz ∧ ∀ wire : Fin 3, ¬ (touches s wire ∧ touches cz wire) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  intro wire both
  have equal := phase_round_conflict _ _ wire (by decide) both.1 both.2
  have low_equal := congrArg PhaseGate.low equal
  exact (by decide : (0 : Fin 3) ≠ 1) low_equal

end QatlibTests.MinimalCliffordMub
