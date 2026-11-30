/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SpinorSampling.NativeRecords.MeasurementGateSemantics
public import Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBornBridge
public import Qatlib.Concepts.SpinorSampling.NativeRecords.LabelPhaseIsometry
public import Qatlib.Concepts.SpinorSampling.Retained.RetainedSpinInstrument

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFNative

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-- Complete fixed-source statement `SCWFPreliminary.ShiftCircuit.multiX_basis`; every original binder, hypothesis, and output is retained. -/
theorem complete_MeasurementGateSemantics_multiX_basis {W : Type*} [DecidableEq W] (cs : List W) (t : W)
    (ws : List W) (x : W → Bool) (hpos : 0 < cs.length)
    (hsize : cs.length ≤ ws.length+2) (hn : (cs ++ t::ws).Nodup)
    (hclean : ∀ w ∈ ws, x w=false) :
    run (multiX cs t ws) x = Function.update x t (x t ^^ cs.all x) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit.multiX_basis cs t ws x hpos hsize hn hclean
end

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-- Complete fixed-source statement `SCWFPreliminary.ShiftCircuit.multiX_legal`; every original binder, hypothesis, and output is retained. -/
theorem complete_MeasurementGateSemantics_multiX_legal {W : Type*} (cs : List W) (t : W) (ws : List W)
    (hn : (cs ++ t::ws).Nodup) : ∀ g ∈ multiX cs t ws, legal g := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit.multiX_legal cs t ws hn
end

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators

/-- Complete fixed-source statement `SCWFPreliminary.ShiftCircuit.native_toffoli_table`; every original binder, hypothesis, and output is retained. -/
theorem complete_MeasurementGateSemantics_native_toffoli_table {n : ℕ} (a b t : Fin n) :
    (toffoliWord a b t).map nativeMatrix = toffoliLocalSteps a b t := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit.native_toffoli_table a b t
end

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators

/-- Complete fixed-source statement `SCWFPreliminary.ShiftCircuit.native_increment_semantics_and_cost`; every original binder, hypothesis, and output is retained. -/
theorem complete_MeasurementGateSemantics_native_increment_semantics_and_cost {n : ℕ} (control : Fin n)
    (axis ws : List (Fin n)) (hsize : axis.length ≤ ws.length+2)
    (hn : (control::(axis++ws)).Nodup) :
    let word := nativeWord (incrementWord control axis ws)
    let gates := word.map nativeMatrix
    let program := reflectionCompile gates
    reflectionLegal gates ∧ QueryCount program=0 ∧ GateCount program=word.length ∧
      ∀ x : Reg n, (∀ w ∈ ws, x w=false) →
        Run (1 : Matrix (Reg n) (Reg n) ℂ) program (Ket x) =
          Ket (axisIncrement (x control) axis x) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit.native_increment_semantics_and_cost control axis ws hsize hn
end

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators

/-- Complete fixed-source statement `SCWFPreliminary.ShiftCircuit.native_spatial_increment_encoded_superposition`; every original binder, hypothesis, and output is retained. -/
theorem complete_MeasurementGateSemantics_native_spatial_increment_encoded_superposition {J : Type*} [Fintype J]
    (d r : ℕ) (j : Fin d) (s : J → Fin d → Fin (2^r)) (spin test : J → Bool) (φ : J → ℂ) :
    Run (1 : Matrix (Reg (registerWidth d r)) (Reg (registerWidth d r)) ℂ)
      (reflectionCompile ((nativeWord (spatialIncrementWord d r j)).map nativeMatrix))
      (∑ i, φ i • Ket (encodeClean d r (s i) (spin i) (test i))) =
      ∑ i, φ i • Ket (encodeClean d r (if test i then decodedNeighbor d r j (s i) else s i) (spin i) (test i)) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit.native_spatial_increment_encoded_superposition d r j s spin test φ
end

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators

/-- Complete fixed-source statement `SCWFPreliminary.ShiftCircuit.native_spatial_reverse_encoded_superposition`; every original binder, hypothesis, and output is retained. -/
theorem complete_MeasurementGateSemantics_native_spatial_reverse_encoded_superposition {J : Type*} [Fintype J]
    (d r : ℕ) (j : Fin d) (s : J → Fin d → Fin (2^r)) (spin test : J → Bool) (φ : J → ℂ) :
    Run (1 : Matrix (Reg (registerWidth d r)) (Reg (registerWidth d r)) ℂ)
      (reflectionCompile ((nativeWord (spatialIncrementWord d r j).reverse).map nativeMatrix))
      (∑ i, φ i • Ket (encodeClean d r (s i) (spin i) (test i))) =
      ∑ i, φ i • Ket (encodeClean d r (if test i then (decodedNeighbor d r j).symm (s i) else s i) (spin i) (test i)) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit.native_spatial_reverse_encoded_superposition d r j s spin test φ
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit

/-- Complete fixed-source statement `SCWFPreliminary.NativeBridge.native_current_law_eq_signed`; every original binder, hypothesis, and output is retained. -/
theorem complete_NativeBornBridge_native_current_law_eq_signed (d r : ℕ) (j : Fin d)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) :
    nativeCurrentLaw d r j a b c k hz =
      signedRecordLaw (spinorCurrentMean a b c k (periodicUnitShift d (2^r)) j)
        (spinor_current_mean_bound a b c k hz (periodicUnitShift d (2^r)) j) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge.native_current_law_eq_signed d r j a b c k hz
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit

/-- Complete fixed-source statement `SCWFPreliminary.NativeBridge.native_spin_law_eq_signed`; every original binder, hypothesis, and output is retained. -/
theorem complete_NativeBornBridge_native_spin_law_eq_signed (d r : ℕ) (p : Fin 3) (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) :
    nativeSpinLaw d r p a b c k hz=signedRecordLaw (pauliField a b c k p)
      (unit_spin_component_bound (pauliField a b c k) (pauli_field_unit a b c k hz) p) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge.native_spin_law_eq_signed d r p a b c k hz
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit

/-- Complete fixed-source statement `SCWFPreliminary.NativeBridge.native_total_record_law_eq`; every original binder, hypothesis, and output is retained. -/
theorem complete_NativeBornBridge_native_total_record_law_eq (d r : ℕ) (a b c k : (Fin d → Fin (2^r)) → ℝ)
    (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1) (nv Kv ns Ks : ℕ) :
    nativeTotalRecordLaw d r a b c k hz nv Kv ns Ks =
      totalRecordLaw (spinorCurrentMean a b c k (periodicUnitShift d (2^r)))
        (spinor_current_mean_bound a b c k hz (periodicUnitShift d (2^r)))
        (pauliField a b c k)
        (fun p x => unit_spin_component_bound (pauliField a b c k) (pauli_field_unit a b c k hz) p x)
        nv Kv ns Ks := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge.native_total_record_law_eq d r a b c k hz nv Kv ns Ks
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit

set_option synthInstance.maxSize 1024 in
/-- Complete fixed-source statement `SCWFPreliminary.NativeBridge.native_estimator_accuracy`; every original binder, hypothesis, and output is retained. -/
theorem complete_NativeBornBridge_native_estimator_accuracy {d r : ℕ} (κ lam U η δ eb : ℚ) (coef : CoefficientCandidateQ)
    (hc : coefficientsGeneratedQ d (2^r) κ lam U η=some coef)
    (hd : 0 < d) (hκ : 0 < κ) (hU : 0 ≤ U) (hη : 0 < η) (hδ : 0 < δ)
    (heb0 : 0 ≤ eb) (heb : eb ≤ coef.maxTargetError) (hγ : 0 < coef.gamma)
    (a b c k : (Fin d → Fin (2^r)) → ℝ) (hz : ∀ x, a x^2+b x^2+c x^2+k x^2=1)
    (u : Fin d → (Fin d → Fin (2^r)) → ℝ) (û : Fin d → (Fin d → Fin (2^r)) → ℚ)
    (hu : ∀ j x, |u j x| ≤ (U : ℝ)) (htarget : ∀ j x, |(û j x : ℝ)-u j x| ≤ (eb : ℝ)) :
    let p := samplePlanQ d r coef.alpha coef.beta (U+eb) coef.gamma η δ
    let e := periodicUnitShift d (2^r)
    finiteBadMass (nativeTotalRecordLaw d r a b c k hz p.velocityRecords p.velocityBlocks p.spinRecords p.spinBlocks)
      (fun z => (totalMedianOutputQ (2^(d*r)) û (fun j => periodicDoubleShift d (2^r) j) coef.alpha coef.beta (U+eb) coef.gamma z : ℝ))
      (spinorDiscreteLoss a b c k u e (2*Real.pi/((2^r : ℕ) : ℝ)) (κ : ℝ) (lam : ℝ)) (η : ℝ) ≤ (δ : ℝ) := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.NativeBridge.native_estimator_accuracy κ lam U η δ eb coef hc hd hκ hU hη hδ heb0 heb hγ a b c k hz u û hu htarget
end

section
open Qatlib.Concepts.SpinorSampling.NativeRecords
open Qatlib.Concepts.SpinorSampling.NativeRecords.LabelPhase
open scoped BigOperators Matrix
variable {I A : Type*} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]

/-- Complete fixed-source statement `SCWFPreliminary.LabelPhase.controlled_embedding_isometry`; every original binder, hypothesis, and output is retained. -/
theorem complete_LabelPhaseIsometry_controlled_embedding_isometry (U : I → Matrix A A ℂ)
    (hU : ∀ i, (U i).conjTranspose*U i=1) :
    (controlledEmbedding U).conjTranspose*controlledEmbedding U=1 := by
  exact Qatlib.Concepts.SpinorSampling.NativeRecords.LabelPhase.controlled_embedding_isometry U hU
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit NativeBridge

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.swap_empty_memory`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedSpinInstrument_swap_empty_memory (u : Bool → ℂ) :
    Run (1 : Matrix (Reg 2) (Reg 2) ℂ) swapProgram (pairInput u (Ket false))=
      pairInput (Ket false) u := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.swap_empty_memory u
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit NativeBridge

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.bell_program_hit_probability`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedSpinInstrument_bell_program_hit_probability (u v : Bool → ℂ) :
    BornProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ) bellProgram (pairInput u v))
      (pairReg true true)=bellProbability u v := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.bell_program_hit_probability u v
end

section
open Qatlib.Concepts.SpinorSampling.Model Qatlib.Concepts.SpinorSampling.NativeRecords Qatlib.Concepts.SpinorSampling.Retained
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators
open ShiftCircuit NativeBridge

/-- Complete fixed-source statement `SCWFPreliminary.RetainedSpin.fresh_captures_joint_hit`; every original binder, hypothesis, and output is retained. -/
theorem complete_RetainedSpinInstrument_fresh_captures_joint_hit {S : Type*} [Fintype S] [Nonempty S]
    (a b c k : S → ℝ) (x y : S) :
    BornProb (Run (1 : Matrix (Reg 2) (Reg 2) ℂ) bellProgram
      (pairInput (fun spin => suppliedSpinState a b c k spin x)
        (fun spin => suppliedSpinState a b c k spin y))) (pairReg true true)=
      bellProbability (complexSpinor a b c k x) (complexSpinor a b c k y)/
        (Fintype.card S : ℝ)^2 := by
  exact Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin.fresh_captures_joint_hit a b c k x y
end

end QatlibTests.SCWFNative
