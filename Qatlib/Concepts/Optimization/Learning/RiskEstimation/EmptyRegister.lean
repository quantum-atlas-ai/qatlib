/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.SimTaylorDefs
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.FiniteGateDescription
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.PhaseReadoutSynthesisDefs

@[expose] public section

/-!
# Phase sensitivity on the empty register

At width zero both gate languages admit only the empty program. Its matrix is the identity,
whereas the scalar sign change is unitary and has squared basis error four. This rules out
two uniform synthesis specifications that include width zero and measure vector error
without quotienting by global phase. The argument leaves positive widths open.
-/

namespace Qatlib.Concepts.RiskEstimation.EmptyRegister

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Matrix
open scoped Classical

/-- A chosen element of `Reg 0` (the type is a subsingleton). -/
def r0 : Reg 0 := fun _ => false

/-- The 1×1 unitary `[-1]` on `Reg 0`. -/
def uNeg : Matrix (Reg 0) (Reg 0) ℂ := fun _ _ => -1

/-- All elements of `Reg 0` coincide. -/
theorem reg0_subsingleton (i j : Reg 0) : i = j := Subsingleton.elim i j

/-- `uNeg` is unitary: on a subsingleton index both products are the identity. -/
theorem neg_unitary : uNeg ∈ Matrix.unitaryGroup (Reg 0) ℂ := by
  constructor
  · ext i j
    rw [reg0_subsingleton i j]
    simp [uNeg, Matrix.mul_apply]
  · ext i j
    rw [reg0_subsingleton i j]
    simp [uNeg, Matrix.mul_apply]

/-- Every gate code is illegal at width `0`. -/
theorem finite_code_legal_zero (g : FiniteGateCode) : finiteCodeLegal 0 g = false := by
  cases g with
  | h w => simp [finiteCodeLegal]
  | x w => simp [finiteCodeLegal]
  | t w => simp [finiteCodeLegal]
  | tdg w => simp [finiteCodeLegal]
  | cx c t => simp [finiteCodeLegal]

/-- Hence a word is legal at width `0` only when it is empty. -/
theorem finite_word_legal_zero_iff (gs : List FiniteGateCode) :
    finiteWordLegal 0 gs = true ↔ gs = [] := by
  induction gs with
  | nil => simp [finiteWordLegal]
  | cons g gs ih =>
    simp [finiteWordLegal, List.all_cons, finite_code_legal_zero]

/-- The empty word runs to the input basis state. -/
theorem finite_word_run_zero_nil (r : Reg 0) :
    finiteWordRun 0 [] (Ket r) = some (Ket r) := by
  simp [finiteWordRun, finiteWordLegal, finiteCodeCircuit, Qatlib.Foundations.QueryWordCore.Circuit.run_nil]

/-- `Ket r0` is the constant-one function on `Reg 0`. -/
theorem ket_r0_eq : Ket r0 = fun _ => (1 : ℂ) := by
  ext i
  have hi := reg0_subsingleton i r0
  subst hi
  simp [Qatlib.Foundations.PureStateMath.Ket]

/-- `uNeg *ᵥ Ket r0` is the constant `-1` function on `Reg 0`. -/
theorem neg_ket_eq : Matrix.mulVec uNeg (Ket r0) = fun _ => (-1 : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, uNeg, ket_r0_eq]

/-- The realised error of the empty word against `uNeg` is exactly `4`. -/
theorem error_zero :
    ∑ i : Reg 0, ‖Ket r0 i - Matrix.mulVec uNeg (Ket r0) i‖ ^ 2 = 4 := by
  have hpt : ∀ i : Reg 0, Ket r0 i - Matrix.mulVec uNeg (Ket r0) i = 2 := by
    intro i
    rw [neg_ket_eq, ket_r0_eq]
    norm_num
  have h4 : ∀ i : Reg 0, ‖Ket r0 i - Matrix.mulVec uNeg (Ket r0) i‖ ^ 2 = (4 : ℝ) := by
    intro i
    rw [hpt i, Complex.norm_ofNat]
    norm_num
  have hsum : ∑ i : Reg 0, ‖Ket r0 i - Matrix.mulVec uNeg (Ket r0) i‖ ^ 2
      = ∑ _i : Reg 0, (4 : ℝ) :=
    Finset.sum_congr rfl (fun i _ => h4 i)
  rw [hsum, Finset.sum_const, Finset.card_univ]
  simp

/-- Uniform finite-gate synthesis fails at width zero and tolerance one. -/
theorem not_has_fixed_gate_backend : ¬ HasFixedGateBackend := by
  rintro ⟨C, hC⟩
  obtain ⟨gs, hlegal, _hlen, hrun⟩ := hC 0 uNeg neg_unitary 1 (by norm_num)
  have hgs : gs = [] := (finite_word_legal_zero_iff gs).mp hlegal
  subst hgs
  obtain ⟨φ, hφrun, hφerr⟩ := hrun r0
  have hφ : φ = Ket r0 := by
    have := finite_word_run_zero_nil r0
    simp [this] at hφrun
    exact hφrun.symm
  subst hφ
  rw [error_zero] at hφerr
  exact absurd hφerr (by norm_num)

/-- There are no local gates on the empty register. -/
theorem zero_wire_local_word (gs : List (LocalQFTGate 0)) : gs = [] := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    cases g with
    | h i => exact Fin.elim0 i
    | cp i _ _ _ => exact Fin.elim0 i
    | swap i _ => exact Fin.elim0 i

/-- The false classifier acts by the scalar minus one. -/
theorem zero_wire_false_classifier :
    encodedSignClassifier 0 (fun _ => false) = uNeg := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [encodedSignClassifier, uNeg]

/-- Every local word has the same nonzero error against this legitimate target. -/
theorem zero_wire_classifier_error (gs : List (LocalQFTGate 0)) :
    localProgramError gs (encodedSignClassifier 0 (fun _ => false))
      r0 = 4 := by
  rw [zero_wire_local_word gs, zero_wire_false_classifier]
  simpa only [localProgramError, localProgramMatrix_nil, Matrix.one_mulVec] using
    error_zero

/-- The quantified synthesis capability fails already on a signed classifier. -/
theorem not_local_classifier_synthesis : ¬ HasLocalPhaseWordClassifierSynthesis := by
  rintro ⟨_, _, hc⟩
  obtain ⟨gs, herr, _⟩ := hc 0 (fun _ => false) 1 (by norm_num)
  have h := herr r0
  rw [zero_wire_classifier_error] at h
  norm_num at h

end Qatlib.Concepts.RiskEstimation.EmptyRegister
