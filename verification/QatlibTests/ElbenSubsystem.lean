module

public import Qatlib.Papers.ElbenRandMeas19.MainResults.RetainedSubsystem
public import QatlibTests.LocalHamming
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Marginal readout of an entangled Bell preparation -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.ElbenSubsystem
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open QatlibTests.LocalHamming
open scoped BigOperators Kronecker Matrix ComplexOrder

/-- Relabel the two-site projector by its retained and discarded coordinates. -/
noncomputable def bellPair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellMatrix.submatrix (finTwoArrowEquiv (Fin 2)).symm (finTwoArrowEquiv (Fin 2)).symm

/-- The reduced state of the Bell pair is maximally mixed. -/
theorem bell_reduction : bellPair.traceRight = (1/2 : ℂ) • (1 : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.traceRight,bellPair,bellMatrix,finTwoArrowEquiv,Fin.sum_univ_two]

/-- The displayed Bell matrix is itself a positive, trace-one joint state. -/
theorem bell_is_density : bellPair.PosSemidef ∧ bellPair.trace = 1 := by
  have adj : bellPairᴴ = bellPair := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [bellPair,bellMatrix,finTwoArrowEquiv,Matrix.conjTranspose_apply]
  have square : bellPair * bellPair = bellPair := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [bellPair,bellMatrix,finTwoArrowEquiv,Matrix.mul_apply,Fintype.sum_prod_type,
        Fin.sum_univ_two]
  constructor
  · simpa only [adj,square] using Matrix.posSemidef_conjTranspose_mul_self bellPair
  · rw [← Matrix.traceRight_trace bellPair,bell_reduction,Matrix.trace_smul,Matrix.trace_one]
    norm_num

/-- Any complete measurement on the discarded qubit gives a retained zero bit with probability 1/2. -/
theorem discarded_bell_probability {Y : Type} [Fintype Y] (F : FinitePOVM Y 2) :
    (∑ t, (bellPair * (Projector {(0 : Fin 2)} ⊗ₖ F.effect t)).trace) = 1/2 := by
  rw [sum_environment_born,bell_reduction,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,
    Qatlib.Concepts.ShadowModels.ShadowChannel.trace_projector_singleton]
  simp

end QatlibTests.ElbenSubsystem
