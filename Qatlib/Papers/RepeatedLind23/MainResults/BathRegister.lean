/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalModel
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegisters

@[expose] public section

/-!
# Addressing the fresh qubits in a deferred RI implementation

A register indexed by bit strings of length `n` stores all `n` bath
qubits. The equivalences expose either the old block or the active
system-bath pair while retaining the same physical tensor product.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Deferred

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

/-- All computational-basis bit strings for the environment. -/
abbrev Bank (n : ℕ) := Fin n → Fin 2

/-- The system with every bath qubit attached. -/
abbrev Space (D n : ℕ) := Fin D × Bank n

/-- Operators on all registers of the deferred circuit. -/
abbrev Full (D n : ℕ) := Matrix (Space D n) (Space D n) ℂ

variable {D n : ℕ}

theorem bank_card (n : ℕ) : Fintype.card (Bank n) = 2 ^ n := by simp [Bank]

/-- The tensor of independent initial bath states. -/
def fresh (B : Fin n → Operator 2) : Matrix (Bank n) (Bank n) ℂ :=
  productMatrix (S := fun _ => Fin 2) (T := fun _ => Fin 2) B

theorem fresh_density {B : Fin n → Operator 2} (hb : ∀ i, IsDensityOperator (B i)) :
    (fresh B).PosSemidef ∧ (fresh B).trace = 1 := by
  unfold fresh
  refine ⟨productMatrix_psd _ (fun i => (hb i).1), ?_⟩
  rw [productMatrix_trace]
  exact Finset.prod_eq_one fun i _ => (hb i).2

/-- Newest bit and the preceding block. -/
def separate (n : ℕ) : Bank (n+1) ≃ Fin 2 × Bank n :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2)).symm

/-- Partition collecting the active system-bath pair. -/
def active (D n : ℕ) : Space D (n+1) ≃ (Fin D × Fin 2) × Bank n :=
  ((Equiv.refl (Fin D)).prodCongr (separate n)).trans (Equiv.prodAssoc _ _ _).symm

/-- Partition collecting the preceding registers. -/
def previous (D n : ℕ) : Space D (n+1) ≃ Space D n × Fin 2 :=
  ((Equiv.refl (Fin D)).prodCongr ((separate n).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- Append one idle qubit to the old state. -/
def append (X : Full D n) (B : Operator 2) : Full D (n+1) :=
  Matrix.reindex (previous D n).symm (previous D n).symm (X ⊗ₖ B)

theorem initial (X : Operator D) (B : Fin (n+1) → Operator 2) :
    X ⊗ₖ fresh B = append (X ⊗ₖ fresh (fun i : Fin n => B i.castSucc)) (B (Fin.last n)) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change X i j * (∏ k, B k (u k) (v k)) = (X i j *
    ∏ k : Fin n, B k.castSucc (u k.castSucc) (v k.castSucc)) *
      B (Fin.last n) (u (Fin.last n)) (v (Fin.last n))
  rw [Fin.prod_univ_castSucc, mul_assoc]

theorem discard_old (X : Full D n) (B : Operator 2) :
    partitionReduce (active D n) (append X B) = X.traceRight ⊗ₖ B := by
  have he (i : Fin D) (a : Fin 2) (u : Bank n) :
      previous D n ((active D n).symm ((i,a),u)) = ((i,u),a) := by
    simp [previous, active]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [partitionReduce, Matrix.traceRight, Matrix.of_apply, Matrix.reindex_apply,
    append, Matrix.submatrix_apply, Equiv.symm_symm, he, Matrix.kronecker_apply, Finset.sum_mul]

theorem discard_all (X : Full D (n+1)) :
    X.traceRight = (partitionReduce (active D n) X).traceRight := by
  let e : Space D (n+1) ≃ Fin D × (Fin 2 × Bank n) :=
    (Equiv.refl (Fin D)).prodCongr (separate n)
  have he := partitionReduce_natural (Equiv.refl (Space D (n+1))) (Equiv.refl (Fin D))
    (separate n) X
  change _ = (partitionReduce (e.trans (Equiv.prodAssoc _ _ _).symm) X).traceRight
  rw [partitionReduce_iterated]
  simpa [e,partitionReduce] using he.symm

end Qatlib.Papers.RepeatedLind23.MainResults.Deferred
