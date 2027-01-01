/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalFactors
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalTheorem

@[expose] public section

/-!
# Action of a polynomial sequence on the initialized signal bit

A controlled application of a unitary multiplies the second output
component by that unitary. The two resulting blocks are the polynomial
pair evaluated directly at the unitary matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix Polynomial
open scoped ComplexConjugate Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU

variable {H I : Type} [Fintype H] [DecidableEq H]

/-- A column split across the two values of the signal bit. -/
def column (P Q : Matrix H I ℂ) : Matrix (Bool × H) I ℂ :=
  Matrix.of fun j i => if j.1 then Q j.2 i else P j.2 i

/-- The rotation on the signal bit, acting identically on the walk space. -/
def turnGate (H : Type) [DecidableEq H] (r : Turn) :=
  rotation r ⊗ₖ (1 : Matrix H H ℂ)

/-- Tensoring a single-qubit rotation with an idle register preserves unitarity. -/
theorem turn_unitary (r : Turn) : turnGate H r ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.kronecker_mem_unitary (rotation_unitary r) (one_mem _)

/-- The two rows of the signal rotation act by the corresponding scalar combinations. -/
theorem turn_column (r : Turn) (P Q : Matrix H I ℂ) :
    turnGate H r * column P Q =
      column (left r • P - conj (right r) • Q) (right r • P + conj (left r) • Q) := by
  ext ⟨b,j⟩ i
  cases b <;>
    simp [turnGate,column,rotation,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,mul_ite,ite_mul] <;> ring

/-- The controlled shift advances only the true branch. -/
theorem control_column (W : Matrix H H ℂ) (P Q : Matrix H I ℂ) :
    controlOracle W * column P Q = column P (W * Q) := by
  ext ⟨b,j⟩ i
  cases b <;> simp [controlOracle,select,column,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [Fintype H] [DecidableEq H] in
/-- Multiplication on the right acts on both rows of a column. -/
theorem column_mul {K : Type} [Fintype I] (P Q : Matrix H I ℂ) (A : Matrix I K ℂ) :
    column P Q * A = column (P*A) (Q*A) := by
  ext ⟨b,j⟩ i
  cases b <;> simp [column,Matrix.mul_apply]

/-- Rotation and shift semantics of a direct polynomial sequence. -/
def response (W : Matrix H H ℂ) :
    {n : ℕ} → {p q : ℂ[X]} → Sequence n p q → Matrix (Bool × H) (Bool × H) ℂ
  | _, _, _, .base r => turnGate H r
  | _, _, _, .next r s => turnGate H r * controlOracle W * response W s

/-- The clean input yields the polynomial pair evaluated on the walk itself. -/
theorem response_column {n : ℕ} {p q : ℂ[X]} (s : Sequence n p q)
    (W : Matrix H H ℂ) :
    response W s * column (1 : Matrix H H ℂ) 0 = column (aeval W p) (aeval W q) := by
  induction s with
  | base r =>
    rw [response,turn_column]
    simp [aeval_C,Algebra.algebraMap_eq_smul_one]
  | next r s ih =>
    rw [response,Matrix.mul_assoc _ (response W s),ih,Matrix.mul_assoc,control_column,turn_column]
    simp [aeval_C,Algebra.algebraMap_eq_smul_one]

/-- Unitarity of the complete polynomial response. -/
theorem response_unitary {n : ℕ} {p q : ℂ[X]} (s : Sequence n p q)
    {W : Matrix H H ℂ} (hw : W ∈ Matrix.unitaryGroup _ ℂ) :
    response W s ∈ Matrix.unitaryGroup _ ℂ := by
  induction s with
  | base r => exact turn_unitary r
  | next r s ih => exact mul_mem (mul_mem (turn_unitary r) (controlOracle_unitary hw)) ih

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
