/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DeferredRun

@[expose] public section

/-!
# A fresh register of a different size at each collision

For the deferred layout of Fig. 1, the last active register can include
the signal-processing bits as well as the physical bath. The register
at every occurrence has its own finite basis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.VariableBath

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel

variable {D n : ℕ}

/-- Independent registers, one at each location. -/
abbrev Bank (A : Fin n → Type) := ∀ i, A i

/-- Joint basis of the system and all fresh registers. -/
abbrev Space (D : ℕ) (A : Fin n → Type) := Fin D × Bank A

/-- Matrices on the system and every supplied register. -/
abbrev Full (D : ℕ) (A : Fin n → Type) := Matrix (Space D A) (Space D A) ℂ

/-- A family of independent finite states or operators. -/
abbrev Supply (A : Fin n → Type) := ∀ i, Matrix (A i) (A i) ℂ

/-- One joint operator per occurrence, with its actual register width. -/
abbrev Gates (D : ℕ) (A : Fin n → Type) :=
  ∀ i, Matrix (Fin D × A i) (Fin D × A i) ℂ

/-- The product state before the first pulse. -/
def fresh {A : Fin n → Type} (B : Supply A) : Matrix (Bank A) (Bank A) ℂ :=
  productMatrix (S := A) (T := A) B

/-- Normalized independent inputs give a normalized positive joint state. -/
theorem fresh_density {A : Fin n → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (B : Supply A) (hb : ∀ i, (B i).PosSemidef ∧ (B i).trace = 1) :
    (fresh B).PosSemidef ∧ (fresh B).trace = 1 := by
  unfold fresh
  refine ⟨productMatrix_psd _ (fun i => (hb i).1), ?_⟩
  rw [productMatrix_trace]
  exact Finset.prod_eq_one fun i _ => (hb i).2

/-- The register family before the last occurrence. -/
abbrev prior (A : Fin (n+1) → Type) (i : Fin n) := A i.castSucc

/-- Bring the last register together with the system. -/
def active (D : ℕ) (A : Fin (n+1) → Type) :
    Space D A ≃ (Fin D × A (Fin.last n)) × Bank (prior A) :=
  ((Equiv.refl (Fin D)).prodCongr (Fin.snocEquiv A).symm).trans (Equiv.prodAssoc _ _ _).symm

/-- Put the last register after the system and its previous registers. -/
def previous (D : ℕ) (A : Fin (n+1) → Type) :
    Space D A ≃ Space D (prior A) × A (Fin.last n) :=
  ((Equiv.refl (Fin D)).prodCongr ((Fin.snocEquiv A).symm.trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- Append an independent state without disturbing any earlier register. -/
def append (A : Fin (n+1) → Type) (X : Full D (prior A))
    (B : Matrix (A (Fin.last n)) (A (Fin.last n)) ℂ) : Full D A :=
  Matrix.reindex (previous D A).symm (previous D A).symm (X ⊗ₖ B)

/-- Splitting the product supply at the last location gives the appended state. -/
theorem initial {A : Fin (n+1) → Type} (X : Operator D) (B : Supply A) :
    X ⊗ₖ fresh B = append A (X ⊗ₖ fresh (A := prior A) (fun i => B i.castSucc))
      (B (Fin.last n)) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change X i j * (∏ k, B k (u k) (v k)) = (X i j *
    ∏ k : Fin n, B k.castSucc (u k.castSucc) (v k.castSucc)) *
      B (Fin.last n) (u (Fin.last n)) (v (Fin.last n))
  rw [Fin.prod_univ_castSucc, mul_assoc]

/-- Tracing out past registers leaves the marginal and a fresh independent input. -/
theorem discard_old {A : Fin (n+1) → Type} [∀ i, Fintype (A i)]
    (X : Full D (prior A)) (B : Matrix (A (Fin.last n)) (A (Fin.last n)) ℂ) :
    partitionReduce (active D A) (append A X B) = X.traceRight ⊗ₖ B := by
  have he (i : Fin D) (a : A (Fin.last n)) (u : Bank (prior A)) :
      previous D A ((active D A).symm ((i,a),u)) = ((i,u),a) := by
    simp [previous, active]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [partitionReduce, Matrix.traceRight, Matrix.of_apply, Matrix.reindex_apply,
    append, Matrix.submatrix_apply, Equiv.symm_symm, he, Matrix.kronecker_apply, Finset.sum_mul]

/-- A joint partial trace equals the trace over the past followed by the last register. -/
theorem discard_all {A : Fin (n+1) → Type} [∀ i, Fintype (A i)] (X : Full D A) :
    X.traceRight = (partitionReduce (active D A) X).traceRight := by
  let e := (Equiv.refl (Fin D)).prodCongr (Fin.snocEquiv A).symm
  have he := partitionReduce_natural (Equiv.refl (Space D A)) (Equiv.refl (Fin D))
    (Fin.snocEquiv A).symm X
  change _ = (partitionReduce (e.trans (Equiv.prodAssoc _ _ _).symm) X).traceRight
  rw [partitionReduce_iterated]
  simpa [e,partitionReduce] using he.symm

end Qatlib.Papers.RepeatedLind23.MainResults.VariableBath
