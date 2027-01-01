/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.BondEdges
import Qatlib.Concepts.Dynamics.Evolution.InteractionEvo.CayleyTransform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli rotations on a bond

The two-CNOT diagonal factor of Eq. (60) in [GroundDBrak24] gives a
two-CNOT rotation for each Pauli product by a local change of basis. These
costs refer to separate rotations. A complete XXZ interaction can instead
use the three-CNOT circuit in `BondProgram`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.PauliBond

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Concepts.InteractionEvo.CayleyTransform (cayley_evolution_conjugate)
open Qatlib.Papers.ManyBodySim96.MainResults (partitionLift_mul evolution_partitionLift)
open BondMatrices BondEmbedding BondProgram SegmentProgram BondEdges

variable {n : ℕ}

/-- The library's `Rz` has diagonal entries `1` and `exp(iθ)`. This is
the scalar correction for a rotation with generator `Z` and signed time `t`. -/
theorem z_pulse (t : ℝ) :
    HamiltonianEvolution PauliZ t =
      Complex.exp (-Complex.I * (t : ℂ)) • Rz (2*t) := by
  unfold HamiltonianEvolution PauliZ Rz
  rw [← diagonal_smul, exp_diagonal, ← diagonal_smul]
  congr 1
  funext b
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  cases b
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Local basis taking `Z` to the Pauli matrix labelled `0=X`, `1=Y` or `2=Z`. -/
def frame (k : Fin 3) : Qubit := ![Hadamard, phaseS * Hadamard, 1] k

/-- All three local changes of basis are unitary. -/
theorem frame_unitary (k : Fin 3) : frame k ∈ Matrix.unitaryGroup Bool ℂ := by
  fin_cases k
  · exact hadamard_unitary
  · exact (Matrix.unitaryGroup Bool ℂ).mul_mem phaseS_unitary hadamard_unitary
  · exact (Matrix.unitaryGroup Bool ℂ).one_mem

/-- Reversing a local frame also uses a unitary single-wire gate. -/
theorem frame_adjoint_unitary (k : Fin 3) : (frame k)ᴴ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp (frame_unitary k)

/-- The orientation of the basis change fixes the sign of the `Y` term. -/
theorem frame_z (k : Fin 3) : frame k * PauliZ * (frame k)ᴴ = pauliBool k.succ := by
  fin_cases k
  · change Hadamard * PauliZ * Hadamardᴴ = PauliX
    rw [hadamard_conjTranspose, hadamard_z_conjugation]
  · change phaseS * Hadamard * PauliZ * (phaseS * Hadamard)ᴴ = pauliYBool
    rw [conjTranspose_mul, hadamard_conjTranspose, mul_assoc phaseS, ← mul_assoc,
      mul_assoc phaseS _ Hadamard, hadamard_z_conjugation]
    ext i j
    cases i <;> cases j <;>
      norm_num [phaseS, PauliX, permMatrix, pauliYBool, Matrix.mul_apply, Fintype.sum_bool]
  · change (1 : Qubit) * PauliZ * (1 : Qubit)ᴴ = PauliZ
    simp

/-- Apply independent basis changes on both sites without a pair gate. -/
def basisWord (e : Edge n) (U V : Qubit) : List (ReflectionGate n) :=
  [.inl (e.b,V), .inl (e.a,U)]

/-- The two local gates realize the tensor product on the addressed pair. -/
theorem basis_spec (e : Edge n) {U V : Qubit}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    Realizes (basisWord e U V) 0 (partitionLift (splitPair e.distinct) (U ⊗ₖ V)) := by
  refine ⟨by simp [basisWord, reflectionLegal, reflectionGateLegal, hU, hV], rfl, ?_⟩
  simp [basisWord, reflectionProgramMatrix, reflectionGateMatrix, pair_tensor]

/-- Rotate a Pauli product with independently specified axes on the two sites. -/
def pauliWord (e : Edge n) (j k : Fin 3) (t : ℝ) : List (ReflectionGate n) :=
  basisWord e (frame j)ᴴ (frame k)ᴴ ++ zzWord e.a e.b t ++ basisWord e (frame j) (frame k)

/-- The two CNOTs implement `exp(−it Pⱼ ⊗ Pₖ)` on the selected pair for
an arbitrary real time, including the sign and the global phase. -/
theorem pauli_execution (e : Edge n) (j k : Fin 3) (t : ℝ) :
    Realizes (pauliWord e j k t) 2 (HamiltonianEvolution
      (wireGate n e.a (pauliBool j.succ) * wireGate n e.b (pauliBool k.succ)) t) := by
  obtain ⟨hl,hc,_,he⟩ := zz_execution e.distinct t
  have hz : Realizes (zzWord e.a e.b t) 2 _ := ⟨hl,hc,he⟩
  have hw := ((basis_spec e (frame_adjoint_unitary j) (frame_adjoint_unitary k)).append hz).append
    (basis_spec e (frame_unitary j) (frame_unitary k))
  let U : Matrix.unitaryGroup (Bool × Bool) ℂ :=
    ⟨frame j ⊗ₖ frame k, tensorGate_unitary (frame_unitary j) (frame_unitary k)⟩
  have hp : (U : Bond) * (PauliZ ⊗ₖ PauliZ) * (U : Bond)ᴴ =
      pauliBool j.succ ⊗ₖ pauliBool k.succ := by
    change (frame j ⊗ₖ frame k) * _ * (frame j ⊗ₖ frame k)ᴴ = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, frame_z, frame_z]
  refine ⟨hw.1, hw.2.1, hw.2.2.trans ?_⟩
  rw [← pair_tensor e.distinct, evolution_partitionLift, evolution_partitionLift, ← hp,
    cayley_evolution_conjugate]
  change _ = partitionLift _ ((frame j ⊗ₖ frame k) * _ * (frame j ⊗ₖ frame k)ᴴ)
  rw [conjTranspose_kronecker, partitionLift_mul, partitionLift_mul, mul_assoc]

/-- A separate XX, YY or ZZ rotation has the same two-CNOT count. -/
theorem component_execution (e : Edge n) (k : Fin 3) (t : ℝ) :
    Realizes (pauliWord e k k t) 2 (HamiltonianEvolution (e.component k) t) :=
  pauli_execution e k k t

/-- Two opposite phase angles realize the exact pulse. The conjugating X
gates apply one phase to each of the two diagonal entries. -/
theorem z_pulse_exact (t : ℝ) :
    HamiltonianEvolution PauliZ t = PauliX * Rz (-t) * PauliX * Rz t := by
  unfold HamiltonianEvolution PauliZ
  rw [← diagonal_smul, exp_diagonal]
  ext a b
  cases a <;> cases b <;>
    simp [Rz, PauliX, permMatrix, Matrix.diagonal_apply, Matrix.mul_apply,
      Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, mul_comm]

/-- Local Clifford frames and X, signed Z phases, and controlled NOT.
Keeping the phase instruction distinct records even angles equal to zero. -/
inductive Pulse (n : ℕ) where
  | basis (wire : Fin n) (axis : Fin 3) (adjoint : Bool)
  | x (wire : Fin n)
  | rz (wire : Fin n) (angle : ℝ)
  | cx (edge : Edge n)

/-- Interpret a pulse as one gate of the addressed register model. -/
def emit : Pulse n → ReflectionGate n
  | .basis a k false => .inl (a, frame k)
  | .basis a k true => .inl (a, (frame k)ᴴ)
  | .x a => .inl (a, PauliX)
  | .rz a θ => .inl (a, Rz θ)
  | .cx e => .inr (e.a, e.b)

/-- The actual phase angles in chronological order. -/
def angles (ps : List (Pulse n)) : List ℝ :=
  ps.filterMap fun p => match p with
    | .rz _ θ => some θ
    | _ => none

/-- Gate table with two explicit phase instructions in the ZZ core. -/
def pulses (e : Edge n) (j k : Fin 3) (t : ℝ) : List (Pulse n) :=
  [.basis e.b k true, .basis e.a j true,
   .cx e, .rz e.b t, .x e.b, .rz e.b (-t), .x e.b, .cx e,
   .basis e.b k false, .basis e.a j false]

/-- The two signed phase gates and two controlled NOT gates are counted
on a single circuit, with exact action on the whole register. -/
theorem pulses_spec (e : Edge n) (j k : Fin 3) (t : ℝ) :
    angles (pulses e j k t) = [t, -t] ∧
    Realizes ((pulses e j k t).map emit) 2 (HamiltonianEvolution
      (wireGate n e.a (pauliBool j.succ) * wireGate n e.b (pauliBool k.succ)) t) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [pulses, emit, reflectionLegal, reflectionGateLegal, frame_unitary, frame_adjoint_unitary,
      e.distinct, rz_unitary, pauliX_unitary]
  · rw [← (pauli_execution e j k t).2.2]
    simp only [pulses, emit, List.map_cons, List.map_nil, pauliWord, basisWord,
      zzWord, List.cons_append, List.nil_append, reflectionProgramMatrix, reflectionGateMatrix,
      z_pulse_exact, ← wireGate_mul, mul_assoc]

end Qatlib.Papers.GroundDBrak24.MainResults.PauliBond
