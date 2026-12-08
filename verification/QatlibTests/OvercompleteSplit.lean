module

public import Qatlib.Papers.OvercompPovm24.MainResults.SplitMean

/-! # Sample splitting on a finite physical POVM -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.OvercompleteSplit

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans
open Qatlib.Papers.OvercompPovm24.MainResults

/-- A separate module consumes the full source endpoint. -/
public theorem source_cross_fit_mean : CrossFitMeanSpec := measured_cross_fit_mean

/-- Reuses both sets of three shots in a physical finite-dimensional POVM estimate. -/
public theorem three_shot_split {X : Type} [Fintype X] [DecidableEq X]
    (E : FinitePOVM X 2) (ρ A : Operator 2) (hρ : IsDensityOperator ρ) (hA : A.IsHermitian)
    (D : (Fin 3 → X) → X → Operator 2) (valid : ∀ x, IsDual E (D x)) :
    (FinDist.independentPair (shotBlock E ρ hρ 3) (shotBlock E ρ hρ 3)).expect
      (crossFitScore D D A (1 / 2)) = (Matrix.trace (A * ρ)).re :=
  @source_cross_fit_mean X _ _ 2 3 3 (by decide) (by decide) E ρ A hρ hA D D valid valid (1 / 2)

end QatlibTests.OvercompleteSplit
