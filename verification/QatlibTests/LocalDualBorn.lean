module

public import Qatlib.Papers.LocalDualKor26.MainResults.FrameMeans
public import Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame

/-! # Fixed and fitted dual frames on a physical finite POVM -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.LocalDualBorn

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LocalDualKor26.MainResults
open scoped InnerProductSpace BigOperators

/-- A single set of optimal operators covers every observable of the measured qubit. -/
public theorem qubit_variance {I : Type} [Fintype I] (E : FinitePOVM I 2) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) (positive : ∀ i, 0 < (povmRecordLaw E ρ hρ).prob i)
    (complete : ∀ A : HermitianMat (Fin 2) ℂ,
      (∀ i, ⟪WeightedFrame.effectVector E i,A⟫_ℝ = 0) → A = 0) :
    ∃ D : I → HermitianMat (Fin 2) ℂ, ∀ A : HermitianMat (Fin 2) ℂ,
      (∑ i, ⟪D i,A⟫_ℝ • WeightedFrame.effectVector E i) = A ∧
      ∀ w : I → ℝ, (∑ i, w i • WeightedFrame.effectVector E i) = A →
      (povmRecordLaw E ρ hρ).variance (fun i => ⟪D i,A⟫_ℝ) ≤ (povmRecordLaw E ρ hρ).variance w :=
  WeightedFrame.born_variance_optimum E ρ hρ positive complete

/-- A separate physical training shot may select any valid dual for the evaluation shot. -/
public theorem fresh_calibration {X : Type} [Fintype X] (E : FinitePOVM X 2)
    (D : X → X → Operator 2) (valid : ∀ x, FrameMeans.IsDual E (D x)) (ρ A : Operator 2)
    (hρ : IsDensityOperator ρ) (hA : A.IsHermitian) :
    (FinDist.independentPair (povmRecordLaw E ρ hρ) (povmRecordLaw E ρ hρ)).expect
      (fun xy => FrameMeans.coefficient (D xy.1) A xy.2) = (Matrix.trace (A * ρ)).re :=
  FrameMeans.independent_fit_mean (povmRecordLaw E ρ hρ) E D valid ρ A hρ hA

end QatlibTests.LocalDualBorn
