/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QLearningGeom03.MainResults.BattleshipOracle
import all Qatlib.Papers.QLearningGeom03.MainResults.BattleshipOracle
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QLearningGeom03.MainResults
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

example {N : ℕ} [NeZero N] (r : ℕ) (a : ZMod N)
    (ψ : QState (ZMod N)) :
    Run (outputOracle (m := 1) (fun x _ => decide (a - x ∈ shipWindow r)))
        [Step.query] (TensorState ψ (outputAnswer (fun _ => true))) =
      TensorState (fun x => epsBS r (a - x) * ψ x) (outputAnswer (fun _ => true)) :=
  Qatlib.Papers.QLearningGeom03.MainResults.battleship_output_query r a ψ

example {N : ℕ} [NeZero N] (r : ℕ) (a : ZMod N) :
    Run (outputOracle (m := 1) (fun x _ => decide (a - x ∈ shipWindow r))) [Step.query]
        (TensorState (fun _ => ((Real.sqrt N : ℝ) : ℂ)⁻¹) (outputAnswer (fun _ => true))) =
      TensorState (fun x => bsMatrix r x a) (outputAnswer (fun _ => true)) :=
  Qatlib.Papers.QLearningGeom03.MainResults.battleship_output_query_uniform r a

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.QLearningGeom03.MainResults.battleship_output_query_uniform
    ``Qatlib.Papers.QLearningGeom03.MainResults.battleship_output_query

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.QLearningGeom03.MainResults.battleship_output_query
    ``Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces.outputOracle_kickback
