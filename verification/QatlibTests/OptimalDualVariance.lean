module

public import Qatlib.Papers.LocalDualKor26.MainResults.OptimalDual
public import Qatlib.Papers.LocalDualKor26.MainResults.SelectionLaw

/-! # Consumers of variance optimality and the evaluation-record boundary -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.OptimalDualVariance
open Qatlib.Papers.LocalDualKor26.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.ExactRank

/-- One optimal family simultaneously compares with every valid dual and every observable. -/
public theorem state_dual_minimum : OptimalDualVariance := optimal_dual_variance

/-- The scoring axis itself can select an operator whose identity estimate has mean two. -/
public theorem same_axis_score (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    (pauliRecordDist ρ hρ).expect (fun o =>
      (Matrix.trace (pauliObservable 1 (fun _ => 0) * SelectionLaw.axisDual o.1 o)).re) = 2 :=
  SelectionLaw.same_shot_identity ρ hρ

end QatlibTests.OptimalDualVariance
