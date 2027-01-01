/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalColumn
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalWalk

@[expose] public section

/-!
# A self-adjoint lift from controlled SELECT in both directions

The two branches of the flag supply U and its adjoint. Their common
prepared column compresses the lift to the original Hermitian block.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- Bit flip acting on the flag while leaving the payload unchanged. -/
def swapBit (H : Type) [DecidableEq H] := PauliX ⊗ₖ (1 : Matrix H H ℂ)

/-- Conjugating a bit flip by the controlled unitary gives a self-adjoint lift. -/
def flag (U : Matrix H H ℂ) := (controlOracle U)ᴴ * swapBit H * controlOracle U

/-- The flag flip is unitary. -/
theorem swap_unitary : swapBit H ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.kronecker_mem_unitary pauliX_unitary (one_mem _)

omit [Fintype H] in
/-- The flag flip is its own adjoint. -/
theorem swap_hermitian : (swapBit H)ᴴ = swapBit H := by
  rw [swapBit,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    PauliX,permMatrix_conjTranspose Bool.not_not]

/-- The lift preserves unitarity. -/
theorem flag_unitary {U : Matrix H H ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    flag U ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (mul_mem (adjoint_unitary (controlOracle_unitary hu)) swap_unitary)
    (controlOracle_unitary hu)

/-- Self-adjointness of the dilation holds without assuming U is self-adjoint. -/
theorem flag_hermitian (U : Matrix H H ℂ) : (flag U)ᴴ = flag U := by
  rw [flag,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,swap_hermitian,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- The flag exchange interchanges the two column blocks. -/
theorem swap_column (P Q : Matrix H I ℂ) :
    swapBit H * column P Q = column Q P := by
  ext ⟨b,i⟩ k
  cases b <;> simp [swapBit,PauliX,permMatrix,column,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [Fintype I] [DecidableEq I] in
/-- On the basis branches the lift applies U and its adjoint in opposite directions. -/
theorem flag_column (U : Matrix H H ℂ) (P Q : Matrix H I ℂ) :
    flag U * column P Q = column (U*Q) (Uᴴ*P) := by
  rw [flag, Matrix.mul_assoc _ (controlOracle U), control_column, Matrix.mul_assoc,
    swap_column, controlOracle_adjoint, control_column]

omit [Fintype I] [DecidableEq I] in
private theorem avg_column (F : Matrix H I ℂ) :
    averageFrame F = column (realPartAmplitude false • F) (realPartAmplitude false • F) := by
  ext ⟨b,i⟩ j
  cases b <;> simp [averageFrame,prepareLift,column,Matrix.mul_apply,realPartAmplitude,ite_mul]

omit [DecidableEq H] [Fintype I] [DecidableEq I] in
private theorem average_column (U V : Matrix H H ℂ) (P Q : Matrix H I ℂ) :
    averageCircuit U V * column P Q = column (V*P) (U*Q) := by
  ext ⟨b,i⟩ j
  cases b <;> simp [averageCircuit,select,column,Matrix.mul_apply,Fintype.sum_prod_type]

omit [Fintype I] [DecidableEq I] in
private theorem average_action (U : Matrix H H ℂ) (F : Matrix H I ℂ) :
    flag U * averageFrame F = averageCircuit Uᴴ U * averageFrame F := by
  rw [avg_column,flag_column,average_column]

omit [Fintype I] [DecidableEq I] in
private theorem mean_self (A : Matrix I I ℂ) : (2 : ℂ)⁻¹ • (A+A) = A := by
  rw [← two_smul ℂ A,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

omit [Fintype I] in
/-- The common prepared frame compresses the self-adjoint lift back to A. -/
theorem flag_encoding {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (ha : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F) :
    ProjectedUnitaryEncoding A (flag U) (averageFrame F) (averageFrame F) := by
  refine ⟨flag_unitary h.unitary,averageFrame_isIsometry h.left_isometry,
    averageFrame_isIsometry h.right_isometry,?_⟩
  have he : compress F Uᴴ F = A := by
    have he' := congrArg Matrix.conjTranspose h.encoded
    simpa only [compress,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,ha.eq] using he'
  have heq : compress (averageFrame F) (flag U) (averageFrame F) =
      compress (averageFrame F) (averageCircuit Uᴴ U) (averageFrame F) := by
    rw [compress,compress,Matrix.mul_assoc,average_action,Matrix.mul_assoc]
  rw [heq,averageCircuit_compress,he,h.encoded,mean_self]

omit [Fintype I] in
/-- The same target is encoded when a parallel copy bit is left idle. -/
theorem parallel_encoding {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (h : ProjectedUnitaryEncoding A U F F) :
    ProjectedUnitaryEncoding A (parallelOracle (J := Bool) U) (averageFrame F) (averageFrame F) := by
  have ha := average_projectedEncoding h h
  rw [mean_self] at ha
  simpa only [averageCircuit,ite_self,parallelOracle] using ha

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
