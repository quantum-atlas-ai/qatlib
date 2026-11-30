/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.RiskEstimation.PopulationGap.SimTaylorDefs
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription

@[expose] public section

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.ContractDefectEvidenceHasFixedGateBackendRegression
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.ReferenceError.MixturePaths
/-!
# Reproducible counterexample: `HasFixedGateBackend` is false

`QAtlaslib.SimTaylor.HasFixedGateBackend` quantifies `∀ (w : ℕ)`, including
`w = 0`.  At width `0`:
* `Reg 0 = Fin 0 → Bool` is a subsingleton (the empty function is its only element);
* every `FiniteGateCode` is illegal, since `finiteCodeLegal 0 g` unfolds to
  `decide (w < 0)` resp. `decide (c < 0 ∧ t < 0 ∧ c ≠ t)`;
* hence the only legal word is `[]`, and `finiteWordRun 0 [] (QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r) = some (QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r)`;
* the 1×1 matrix `U = fun _ _ => -1` is unitary, but `U *ᵥ QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r = fun _ => -1`, so
  the realised error is `∑ i : Reg 0, ‖QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r i − (U *ᵥ QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r) i‖^2 = |1 − (−1)|^2 = 4`,
  violating `≤ ε^2` for every `ε < 2` (e.g. `ε = 1`).

This file proves `¬ HasFixedGateBackend`.  The contract statements that contain
`(HasFixedGateBackend) ∧ …` as a bare conjunct are therefore false as stated.
-/

namespace QatlasEvidence

open Qatlib.Concepts.RiskEstimation.PopulationGap
open scoped Classical BigOperators

set_option autoImplicit false

/-- A chosen element of `Reg 0` (the type is a subsingleton). -/
def r0 : Qatlib.Foundations.PureStateMath.Reg 0 := fun _ => false

/-- The 1×1 unitary `[-1]` on `Reg 0`. -/
def uNeg : Matrix (Qatlib.Foundations.PureStateMath.Reg 0) (Qatlib.Foundations.PureStateMath.Reg 0) ℂ := fun _ _ => -1

/-- All elements of `Reg 0` coincide. -/
theorem reg0_subsingleton (i j : Qatlib.Foundations.PureStateMath.Reg 0) : i = j := Subsingleton.elim i j

/-- `uNeg` is unitary: on a subsingleton index both products are the identity. -/
theorem uNeg_unitary : uNeg ∈ Matrix.unitaryGroup (Qatlib.Foundations.PureStateMath.Reg 0) ℂ := by
  constructor
  · ext i j
    rw [reg0_subsingleton i j]
    simp [uNeg, Matrix.mul_apply]
  · ext i j
    rw [reg0_subsingleton i j]
    simp [uNeg, Matrix.mul_apply]

/-- Every gate code is illegal at width `0`. -/
theorem finiteCodeLegal_zero (g : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.FiniteGateCode) : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal 0 g = false := by
  cases g with
  | h w => simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]
  | x w => simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]
  | t w => simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]
  | tdg w => simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]
  | cx c t => simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]

/-- Hence a word is legal at width `0` only when it is empty. -/
theorem finiteWordLegal_zero_iff (gs : List Qatlib.Concepts.GateVocabulary.FiniteGateDescription.FiniteGateCode) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 0 gs = true ↔ gs = [] := by
  induction gs with
  | nil => simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal]
  | cons g gs ih =>
    simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal, List.all_cons, finiteCodeLegal_zero]

/-- The empty word runs to the input basis state. -/
theorem finiteWordRun_zero_nil (r : Qatlib.Foundations.PureStateMath.Reg 0) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 0 [] (Qatlib.Foundations.PureStateMath.Ket r) = some (Qatlib.Foundations.PureStateMath.Ket r) := by
  simp [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun, Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal, Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit, Qatlib.Foundations.QueryWordCore.Circuit.run_nil]

/-- `QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r0` is the constant-one function on `Reg 0`. -/
theorem ket_r0_eq : Qatlib.Foundations.PureStateMath.Ket r0 = fun _ => (1 : ℂ) := by
  ext i
  have hi := reg0_subsingleton i r0
  subst hi
  simp [Qatlib.Foundations.PureStateMath.Ket]

/-- `uNeg *ᵥ QAtlaslib.Concepts.MbqcFlow.FlowDecision.Ket r0` is the constant `-1` function on `Reg 0`. -/
theorem uNeg_ket_r0_eq : Matrix.mulVec uNeg (Qatlib.Foundations.PureStateMath.Ket r0) = fun _ => (-1 : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, uNeg, ket_r0_eq]

/-- The realised error of the empty word against `uNeg` is exactly `4`. -/
theorem error_zero :
    ∑ i : Qatlib.Foundations.PureStateMath.Reg 0, ‖Qatlib.Foundations.PureStateMath.Ket r0 i - Matrix.mulVec uNeg (Qatlib.Foundations.PureStateMath.Ket r0) i‖ ^ 2 = 4 := by
  have hpt : ∀ i : Qatlib.Foundations.PureStateMath.Reg 0, Qatlib.Foundations.PureStateMath.Ket r0 i - Matrix.mulVec uNeg (Qatlib.Foundations.PureStateMath.Ket r0) i = 2 := by
    intro i
    rw [uNeg_ket_r0_eq, ket_r0_eq]
    norm_num
  have h4 : ∀ i : Qatlib.Foundations.PureStateMath.Reg 0, ‖Qatlib.Foundations.PureStateMath.Ket r0 i - Matrix.mulVec uNeg (Qatlib.Foundations.PureStateMath.Ket r0) i‖ ^ 2 = (4 : ℝ) := by
    intro i
    rw [hpt i, Complex.norm_ofNat]
    norm_num
  have hsum : ∑ i : Qatlib.Foundations.PureStateMath.Reg 0, ‖Qatlib.Foundations.PureStateMath.Ket r0 i - Matrix.mulVec uNeg (Qatlib.Foundations.PureStateMath.Ket r0) i‖ ^ 2
      = ∑ _i : Qatlib.Foundations.PureStateMath.Reg 0, (4 : ℝ) :=
    Finset.sum_congr rfl (fun i _ => h4 i)
  rw [hsum, Finset.sum_const, Finset.card_univ]
  simp

/-- **Main claim.** The vocabulary statement `HasFixedGateBackend` is false. -/
theorem not_HasFixedGateBackend : ¬ HasFixedGateBackend := by
  rintro ⟨C, hC⟩
  obtain ⟨gs, hlegal, _hlen, hrun⟩ := hC 0 uNeg uNeg_unitary 1 (by norm_num)
  have hgs : gs = [] := (finiteWordLegal_zero_iff gs).mp hlegal
  subst hgs
  obtain ⟨φ, hφrun, hφerr⟩ := hrun r0
  have hφ : φ = Qatlib.Foundations.PureStateMath.Ket r0 := by
    have := finiteWordRun_zero_nil r0
    simp [this] at hφrun
    exact hφrun.symm
  subst hφ
  rw [error_zero] at hφerr
  exact absurd hφerr (by norm_num)

end QatlasEvidence

end QatlibTests.ContractDefectEvidenceHasFixedGateBackendRegression
