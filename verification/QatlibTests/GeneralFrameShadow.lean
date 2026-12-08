module

public import Qatlib.Papers.GenFrameShad23.MainResults.BornFrame
public import Qatlib.Papers.GenFrameShad23.MainResults.ZeroObservable

/-! # Weighted frame reconstruction and its scalar-score boundary -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GeneralFrameShadow

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.GenFrameShad23.MainResults
open Qatlib.Papers.LocalDualKor26.MainResults.WeightedFrame
open scoped BigOperators InnerProductSpace ComplexOrder

/-- The ordinary consumer calls the proof of the fixed source contract. -/
public theorem source_born_weighted_dual : BornWeightedDualSpec := born_weighted_dual

/-- The witness for the zero observable satisfies the measurement completeness assumption. -/
public theorem scalar_split_complete (A : HermitianMat (Fin 1) ℂ)
    (hA : ∀ i, ⟪effectVector splitScalarPOVM i, A⟫_ℝ = 0) : A = 0 :=
  split_scalar_informationally_complete A hA

/-- A physical instance of the boundary consumer has a Born probability of one half. -/
public theorem scalar_split_mass :
    (povmRecordLaw splitScalarPOVM (1 : Operator 1) split_scalar_identity_is_density).prob true = 1 / 2 :=
  split_scalar_born_probability _ _ _

end QatlibTests.GeneralFrameShadow
