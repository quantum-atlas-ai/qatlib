/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ShadowHam24.MainResults.Lemma5PureShadow
public import Qatlib.Papers.ShadowHam24.MainResults.CopyBoundary
public import Qatlib.Concepts.Information.Statistics.FreshCopyExec.QpeConsumers.LocalCopyWordSemantics
public import Qatlib.Foundations.Information.States.TensorRegisters.SwapReadout.BranchWeights

/-!
# Pauli shadow rotation and conjugate-pair readout

Figure 1 of arXiv:2407.21775v2 uses one controlled NOT and one Hadamard
per site. The Pauli convention is `X^i Z^j`. The source orders the Pauli
labels by flip then phase, while the Bell circuit wire order is phase
then flip. The conversion below also gives the complete workspace action.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open scoped BigOperators

namespace Qatlib.Papers.ShadowHam24

open Qatlib.Papers.ShadowHam24.MainResults (shadowTransform shadowState rankOne bellVector
  pure_shadow_eq)

/-- The local normalized source operator `X^i Z^j / √2`. -/
def normalizedPauli (i j : Bool) : Matrix Bool Bool ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • (PauliX ^ i.toNat * PauliZ ^ j.toNat)

/-- The normalized Pauli operator family on the full bit string register. -/
def normalizedPauliFamily (n : ℕ) (a : Reg n × Reg n) : Matrix (Reg n) (Reg n) ℂ :=
  fun x y => ∏ k, normalizedPauli (a.1 k) (a.2 k) (x k) (y k)

/-- The logical flip and phase register order converted to the Bell gate
wire order. For state inputs, the two corresponding registers carry the
column-major matrix coordinates. -/
def pauliPairWires (n : ℕ) : (Reg n × Reg n) ≃ (Fin n → Bool × Bool) where
  toFun a k := (a.2 k, a.1 k)
  invFun a := (fun k => (a k).2, fun k => (a k).1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The local CNOT followed by Hadamard decodes the normalized Pauli
matrix entries in the source flip-phase convention. -/
theorem bellPair_decode_pauli (a x : Bool × Bool) :
    localCopyBellPairMatrixᴴ a x = normalizedPauli a.2 a.1 x.2 x.1 := by
  rcases a with ⟨j, i⟩
  rcases x with ⟨y, x⟩
  cases i <;> cases j <;> cases x <;> cases y <;>
    simp [localCopyBellPairMatrix, normalizedPauli, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Hadamard,
      tensorGate_apply, CNOT, cnotFlip, PauliX, PauliZ, permMatrix,
      Matrix.one_apply, Matrix.diagonal_apply]

/-- Figure 1 executed on the existing disjoint data and copy wires. The
other wires are idle throughout the gate list. -/
def pauliShadowWord (n : ℕ) : List (ReflectionGate (3 * n + 2)) :=
  reflectionAdjoint (localCopyBellSteps n)

/-- The actual gate word is legal and contains exactly `n` CNOTs and `n`
single-qubit gates. -/
theorem pauliShadowWord_cost (n : ℕ) :
    reflectionLegal (pauliShadowWord n) ∧ (pauliShadowWord n).length = 2 * n ∧
      ((pauliShadowWord n).filter fun g => g.isRight).length = n ∧
      ((pauliShadowWord n).filter fun g => g.isLeft).length = n := by
  refine ⟨reflectionAdjoint_legal _ (localCopyBellSteps_legal n), ?_, ?_, ?_⟩
  · rw [pauliShadowWord, reflectionAdjoint_length, localCopyBellSteps_length]
  · have hkind : (fun g : ReflectionGate (3 * n + 2) => g.isRight) ∘ reflectionGateAdjoint =
        Sum.isRight := by
      funext g
      cases g <;> rfl
    simp only [pauliShadowWord, reflectionAdjoint, List.filter_map, hkind, List.filter_reverse,
      List.length_map, List.length_reverse]
    rw [localCopyBellSteps, List.filter_flatMap, List.length_flatMap]
    change ((List.finRange n).map (fun _ => 1)).sum = n
    simp [List.map_const', List.sum_replicate]
  · have hkind : (fun g : ReflectionGate (3 * n + 2) => g.isLeft) ∘ reflectionGateAdjoint =
        Sum.isLeft := by
      funext g
      cases g <;> rfl
    simp only [pauliShadowWord, reflectionAdjoint, List.filter_map, hkind, List.filter_reverse,
      List.length_map, List.length_reverse]
    rw [localCopyBellSteps, List.filter_flatMap, List.length_flatMap]
    change ((List.finRange n).map (fun _ => 1)).sum = n
    simp [List.map_const', List.sum_replicate]

/-- On the active wires, the actual CNOT–Hadamard gate list implements the
source Pauli-shadow rotation. Its matrix on the idle wires is the identity. -/
theorem pauliShadowWord_matrix (n : ℕ) :
    reflectionProgramMatrix (pauliShadowWord n) =
      relabelGate (localCopyPairSplit n).symm
        (TensorGate (1 : Matrix (Bool × (Reg n × Bool)) (Bool × (Reg n × Bool)) ℂ)
          (relabelGate (pauliPairWires n) (shadowTransform (normalizedPauliFamily n)))) := by
  rw [pauliShadowWord, reflectionAdjoint_matrix _ (localCopyBellSteps_legal n),
    localCopyBellSteps_eq_pairLift, localCopyPairLift_adjoint]
  unfold localCopyPairLift
  congr 2
  ext a x
  simpa [localCopyPairProduct, relabelGate, shadowTransform, normalizedPauliFamily, pauliPairWires]
    using (Finset.prod_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
      bellPair_decode_pauli (a k) (x k)))

/-- On the supplied conjugate pair, the logical action synthesized above
returns the exact normalized-Pauli coefficients of the pure density matrix. -/
theorem pauliShadowWord_pure_coefficients (n : ℕ) (ψ : Reg n → ℂ) :
    shadowTransform (normalizedPauliFamily n) *ᵥ bellVector ψ =
      shadowState (rankOne ψ) (normalizedPauliFamily n) :=
  (pure_shadow_eq ψ _).symm

/-- Embed a logical state into the physical layout with a separate idle-wire state. -/
def shadowWithIdle (n : ℕ) (idle : QState (Bool × (Reg n × Bool)))
    (v : QState (Reg n × Reg n)) : QState (Reg (3 * n + 2)) :=
  relabelState (localCopyPairSplit n).symm (TensorState idle (relabelState (pauliPairWires n) v))

/-- Running the gate list on the conjugate-pair amplitudes yields the exact
pure-state Pauli shadow on the logical wires and preserves the idle state. -/
theorem pauliShadowWord_prepares (n : ℕ) (idle : QState (Bool × (Reg n × Bool)))
    (ψ : Reg n → ℂ) :
    ApplyGate (reflectionProgramMatrix (pauliShadowWord n)) (shadowWithIdle n idle (bellVector ψ)) =
      shadowWithIdle n idle (shadowState (rankOne ψ) (normalizedPauliFamily n)) := by
  rw [pauliShadowWord_matrix]
  simp only [shadowWithIdle, applyGate_relabelGate, applyGate_tensorGate, applyGate_one]
  rw [show ApplyGate (shadowTransform (normalizedPauliFamily n)) (bellVector ψ) =
      shadowState (rankOne ψ) (normalizedPauliFamily n) from pauliShadowWord_pure_coefficients n ψ]

section CopyReadout

open Qatlib.Foundations.TensorRegisters.SwapReadout (outcomeWeight normalized_outcome_weights)
open Qatlib.Papers.ShadowHam24.MainResults.CopyBoundary

/-- The one-pair decision reports large overlap on a zero SWAP-test outcome
unless both independent fair bits are true. -/
def conjugatePairDecide (aux : Bool) (fair : Bool × Bool) : Bool :=
  !aux && !(fair.1 && fair.2)

/-- Acceptance probability for the joint experiment on the actual SWAP-test
ancilla and two independent fair bits. -/
def pairDecisionWeight {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) : ℝ :=
  (∑ b : Bool, ∑ coins : Bool × Bool,
    if conjugatePairDecide b coins then outcomeWeight ψ (conjugateState ψ) b else 0) / 4

/-- The actual one-pair acceptance probability in terms of conjugate overlap. -/
theorem pairDecisionWeight_eq {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) (hψ : stateNormalised ψ) :
    pairDecisionWeight ψ = 3 * (1 + ‖conjugateOverlap ψ‖ ^ 2) / 8 := by
  have hconj : (∑ i, Complex.normSq (conjugateState ψ i)) = 1 := by
    simpa [conjugateState, stateNormalised] using hψ
  have h := (normalized_outcome_weights ψ (conjugateState ψ) hψ hconj).1
  change outcomeWeight ψ (conjugateState ψ) false = (1 + Complex.normSq (conjugateOverlap ψ)) / 2 at h
  simp [pairDecisionWeight, Fintype.sum_prod_type, conjugatePairDecide,
    h, Complex.sq_norm]
  ring

/-- Theorem 4's one-conjugate-pair algorithm has success at least `13/24`
on either side of the promise, using a single SWAP test and two fair bits. -/
theorem conjugatePair_success {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) (hψ : stateNormalised ψ) :
    (‖conjugateOverlap ψ‖ ≤ 1 / 3 → 13 / 24 ≤ 1 - pairDecisionWeight ψ) ∧
      (2 / 3 ≤ ‖conjugateOverlap ψ‖ → 13 / 24 ≤ pairDecisionWeight ψ) := by
  rw [pairDecisionWeight_eq ψ hψ]
  have hnonneg := norm_nonneg (conjugateOverlap ψ)
  constructor
  · intro h
    have hs : ‖conjugateOverlap ψ‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by gcongr
    linarith
  · intro h
    have hs : (2 / 3 : ℝ) ^ 2 ≤ ‖conjugateOverlap ψ‖ ^ 2 := by gcongr
    linarith

end CopyReadout

end Qatlib.Papers.ShadowHam24
