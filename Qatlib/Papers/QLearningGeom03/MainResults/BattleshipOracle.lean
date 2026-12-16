/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QLearningGeom03.MainResults.Battleship
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.OutputOracle

@[expose] public section

/-!
# Battleship output queries

Sections 2 and 6 of [HunzikerEtAl2003] use a phase query for membership in
a translated window. The answer register can be prepared once and returned
unchanged by the query.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QLearningGeom03.MainResults

open Qatlib.Papers.QLearningGeom03.MainResults
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

/-- A register-output query for the ship centered at `a` multiplies the input
amplitude at `x` by the battleship sign `epsBS r (a - x)`. The one-bit
Hadamard answer state for the label one is unchanged. -/
theorem battleship_output_query {N : ℕ} [NeZero N] (r : ℕ) (a : ZMod N)
    (ψ : QState (ZMod N)) :
    Run (outputOracle (m := 1) (fun x _ => decide (a - x ∈ shipWindow r)))
        [Step.query] (TensorState ψ (outputAnswer (fun _ => true))) =
      TensorState (fun x => epsBS r (a - x) * ψ x) (outputAnswer (fun _ => true)) := by
  rw [outputOracle_kickback]
  congr 1
  funext x
  by_cases hx : a - x ∈ shipWindow r <;>
    simp [binaryCharacter, epsBS, hx]

/-- On the uniform input state, the phase-marked output amplitudes form the
column of the source battleship matrix indexed by the ship position. -/
theorem battleship_output_query_uniform {N : ℕ} [NeZero N] (r : ℕ) (a : ZMod N) :
    Run (outputOracle (m := 1) (fun x _ => decide (a - x ∈ shipWindow r))) [Step.query]
        (TensorState (fun _ => ((Real.sqrt N : ℝ) : ℂ)⁻¹) (outputAnswer (fun _ => true))) =
      TensorState (fun x => bsMatrix r x a) (outputAnswer (fun _ => true)) := by
  rw [battleship_output_query]
  congr 1
  funext x
  exact mul_comm _ _

end Qatlib.Papers.QLearningGeom03.MainResults
