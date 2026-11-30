/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MbqcFlow.FlowDecision.StoppingReference
public import Qatlib.Foundations.PureStateMath.Qubit
public import QatlibTests.StoppingPolicyJointLawRegression

@[expose] public section

open Qatlib.Foundations.PureStateMath

/-! Regression entry for the measurement-composition material.
The complete model, statements, proofs and actual consumers are pending.
Import wiring is not mathematical completion evidence. -/
set_option autoImplicit false

/-! After the halt the genuine joint state is retained, then an `X` measurement and a `Z = 1` measurement are applied; the reference is not reset. -/
namespace Tests.StoppingReferenceMeasurements
open Matrix
open Tests.StoppingReference
open scoped Classical ComplexOrder BigOperators
set_option maxHeartbeats 1000000
noncomputable section

def bellRho : Matrix (Fin 2×Fin 2) (Fin 2×Fin 2) ℂ :=
  (1/2:ℂ) • Qatlib.Foundations.PureStateMath.Reflection.outerProduct (fun x : Fin 2×Fin 2 => if x.1=x.2 then 1 else 0)

theorem bell_positive : bellRho.PosSemidef :=
  (Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_posSemidef _).smul (by rw [Complex.nonneg_iff]; norm_num : (0:ℂ)≤1/2)

theorem bell_trace : Matrix.trace bellRho=1 := by
  norm_num [bellRho,Qatlib.Foundations.PureStateMath.Reflection.outerProduct,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]

def jointBasis (i j : Fin 2) : Matrix (Fin 2×Fin 2) (Fin 2×Fin 2) ℂ :=
  Qatlib.Foundations.PureStateMath.Reflection.outerProduct (Qatlib.Foundations.PureStateMath.Ket (i,j))

set_option backward.isDefEq.respectTransparency false in
theorem selected :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (Qatlib.Concepts.MbqcFlow.FlowDecision.finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True)) bellRho =
      (1/2:ℂ) • jointBasis 0 0 := by
  have hm : Qatlib.Concepts.MbqcFlow.FlowDecision.finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True) =
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument (D:=2)).branch 0 := by
    apply LinearMap.ext
    intro A
    exact z_one A
  rw [hm]
  ext ⟨a,r⟩ ⟨b,s⟩
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;>
    norm_num [Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft,Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument,Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_projector_apply,
      bellRho,jointBasis,Qatlib.Foundations.PureStateMath.Reflection.outerProduct,Qatlib.Foundations.PureStateMath.Ket,Qatlib.Foundations.InstrumentCore.Measurement.Projector,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct]

theorem event_mass : Qatlib.Concepts.MbqcFlow.FlowDecision.finiteEventProb zI zDest zeroPrice 1 () (PartialTrace bellRho)
    (Qatlib.Concepts.MbqcFlow.FlowDecision.haltPredicate (fun _ => True))=1/2 := by
  rw [← Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference.reference_event_mass,← Qatlib.Concepts.MbqcFlow.FlowDecision.finiteHaltEvent,selected]
  norm_num [jointBasis,Qatlib.Foundations.PureStateMath.Reflection.outerProduct,Qatlib.Foundations.PureStateMath.Ket,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem conditional_joint :
    Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference.normalizeJoint (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (Qatlib.Concepts.MbqcFlow.FlowDecision.finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True)) bellRho)=
      jointBasis 0 0 := by
  rw [selected]
  have ht : Matrix.trace ((1/2:ℂ) • jointBasis 0 0)=1/2 := by
    norm_num [jointBasis,Qatlib.Foundations.PureStateMath.Reflection.outerProduct,Qatlib.Foundations.PureStateMath.Ket,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference.normalizeJoint,ht]
  norm_num [smul_smul]

def liftLeft {D E R : ℕ} (T : Operator D→ₗ[ℂ]Operator E) :
    Matrix (Fin D×Fin R) (Fin D×Fin R) ℂ→ₗ[ℂ]Matrix (Fin E×Fin R) (Fin E×Fin R) ℂ where
  toFun := Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft T
  map_add' A B := by
    ext x y
    change T ((fun i j => A (i,x.2) (j,y.2)) + (fun i j => B (i,x.2) (j,y.2))) x.1 y.1 = _
    exact congrArg (fun M : Operator E => M x.1 y.1)
      (T.map_add (fun i j => A (i,x.2) (j,y.2)) (fun i j => B (i,x.2) (j,y.2)))
  map_smul' a A := by
    ext x y
    change T (a • (fun i j => A (i,x.2) (j,y.2))) x.1 y.1 = _
    exact congrArg (fun M : Operator E => M x.1 y.1)
      (T.map_smul a (fun i j => A (i,x.2) (j,y.2)))

def xThenOne : Operator 2→ₗ[ℂ]Operator 2 :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument.branch (1:Fin 2)).comp (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)

theorem xThenOne_cp : Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive xThenOne :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument.cp (1:Fin 2)).comp (Qatlib.Concepts.AdaptiveCP.BranchTrace.completelyPositive_conjBranch Qatlib.Concepts.ChannelTheory.Stinespring.pauliX)

theorem actual_x_unitary : Qatlib.Concepts.ChannelTheory.Stinespring.pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Qatlib.Concepts.ChannelTheory.Stinespring.pauliX,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply]

theorem actual_instrument_branch :
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.measuredInstrument Qatlib.Concepts.ChannelTheory.Stinespring.pauliX actual_x_unitary).branch 1=xThenOne := rfl

set_option backward.isDefEq.respectTransparency false in
theorem actual_downstream :
    liftLeft (R:=2) xThenOne
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference.normalizeJoint (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (Qatlib.Concepts.MbqcFlow.FlowDecision.finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True)) bellRho)) =
        jointBasis 1 0 := by
  rw [conditional_joint]
  ext ⟨a,r⟩ ⟨b,s⟩
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;>
    norm_num [liftLeft,Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft,xThenOne,LinearMap.comp_apply,Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument,Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_projector_apply,
      Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply,Matrix.mul_apply,Fin.sum_univ_two,Qatlib.Concepts.ChannelTheory.Stinespring.pauliX,jointBasis,Qatlib.Foundations.PureStateMath.Reflection.outerProduct,Qatlib.Foundations.PureStateMath.Ket,
      Matrix.vecMul,dotProduct,Matrix.conjTranspose_apply,Qatlib.Foundations.InstrumentCore.Measurement.Projector]

theorem same_event_downstream :
    liftLeft (R:=2) xThenOne
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (Qatlib.Concepts.MbqcFlow.FlowDecision.finiteEventMap zI zDest zeroPrice 1 () (Qatlib.Concepts.MbqcFlow.FlowDecision.haltPredicate (fun _ => True))) bellRho) =
        (1/2:ℂ) • jointBasis 1 0 := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference.reference_downstream zI zDest zeroPrice 1 () (Qatlib.Concepts.MbqcFlow.FlowDecision.haltPredicate (fun _ => True))
    bellRho bell_positive (liftLeft xThenOne),event_mass]
  rw [show Qatlib.Concepts.MbqcFlow.FlowDecision.finiteEventMap zI zDest zeroPrice 1 () (Qatlib.Concepts.MbqcFlow.FlowDecision.haltPredicate (fun _ => True)) =
      Qatlib.Concepts.MbqcFlow.FlowDecision.finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True) from rfl,actual_downstream]
  norm_num

theorem reference_readout_changed :
    jointBasis 1 0 (1,0) (1,0)=1 ∧ jointBasis 1 0 (1,1) (1,1)=0 := by
  norm_num [jointBasis,Qatlib.Foundations.PureStateMath.Reflection.outerProduct,Qatlib.Foundations.PureStateMath.Ket]

end
end Tests.StoppingReferenceMeasurements
