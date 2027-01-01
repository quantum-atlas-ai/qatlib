/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalWord
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

/-!
# The prepared reflection and walk of Eqs. (46) and (47)

The word represents a single literal walk. The amplified simulation uses
both directions of the conjugated SELECT and has a separate count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.Reflection

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The negative sign convention for reflection in Eq. (46). -/
def mirror (F : Matrix H I ℂ) := 1 - (2 : ℂ) • (F * Fᴴ)

theorem mirror_unitary {F : Matrix H I ℂ} (h : IsIsometry F) :
    mirror F ∈ Matrix.unitaryGroup _ ℂ := by
  have hu := reflectionAbout_unitary (rangeProjector_isOrthogonalProjector h)
  rw [show mirror F = -ReflectionAbout (rangeProjector F) by
    rw [ReflectionAbout,neg_sub]; rfl]
  rw [Matrix.mem_unitaryGroup_iff', star_neg, neg_mul_neg]
  exact Matrix.mem_unitaryGroup_iff'.mp hu

omit [DecidableEq I] in
theorem mirror_conjugate (F : Matrix H I ℂ) {P : Matrix H H ℂ}
    (hp : P ∈ Matrix.unitaryGroup _ ℂ) :
    P * mirror F * Pᴴ = mirror (P * F) := by
  have h : P * Pᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hp)
  simp only [mirror, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A word over SELECT with PREPARE and its inverse made explicit. -/
def walkWord (P : Matrix H H ℂ) (F : Matrix H I ℂ) : List (AdjointStep H) :=
  [.gate P, .gate (mirror F), .gate Pᴴ, .forward]

theorem walk (c : H → ℂ) (z : H) (U : H → Matrix I I ℂ)
    (hc : 0 < coefficientMass c) (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ) :
    let S := select (phaseAbsorbed c U)
    let P := prepareRegister (I := I) (coefficientPrepare c z)
    let w := walkWord P (prepareLift (Qatlib.Foundations.PureStateMath.Ket z))
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 1 ∧ adjointGateCount w = 3 ∧
    evaluate S w ∈ Matrix.unitaryGroup _ ℂ ∧
    evaluate S w = mirror (prepareLift (I := I) (coefficientAmplitude c)) * S := by
  intro S P w
  have hp : P ∈ Matrix.unitaryGroup _ ℂ :=
    prepareRegister_unitary (coefficientPrepare_unitary c z hc)
  have hw : WellFormedAdjointCircuit w := by
    simp only [w, walkWord, WellFormedAdjointCircuit.gate_cons_iff,
      WellFormedAdjointCircuit.forward_cons_iff]
    exact ⟨hp,mirror_unitary (prepareLift_isIsometry _
      (by simp [Qatlib.Foundations.PureStateMath.Ket])),adjoint_unitary hp,by simp⟩
  refine ⟨hw,rfl,rfl,hw.evaluate_unitary
    (select_unitary _ (phaseAbsorbed_unitary c U hu)),?_⟩
  simp only [w,walkWord,evaluate,instructionMatrix,Matrix.mul_one,← Matrix.mul_assoc]
  rw [mirror_conjugate _ hp]
  unfold P
  rw [coefficientPrepare_register_action]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
