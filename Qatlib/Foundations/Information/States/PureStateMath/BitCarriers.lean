/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Canonical bit-carrier equivalences and matrix reindexing bridges

Provides lightweight (`Q = 0`, Mathlib-only) canonical equivalences between the three
binary index carriers used across quantum circuit and information formalizations:
`Bool`, `Fin 2`, and `ZMod 2`, together with their pointwise multi-wire lifts and
algebra-preserving `reindexMatrix` transport lemmas.

## Main statements

* `boolEquivZMod2`, `fin2EquivZMod2`, `wireBoolEquivZMod2`: canonical bit-carrier equivalences.
* `reindexMatrix_mul`, `reindexMatrix_conjTranspose`, `reindexMatrix_trace`: matrix algebra
  transport across index equivalences.
* `reindexMatrix_comm_iff`, `reindexMatrix_eq_scalar_iff`: direct commutant and scalar-operator
  transport between `Wire → Bool` and `Wire → ZMod 2` representations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.PureStateMath.BitCarriers

open Matrix
open scoped Matrix ComplexOrder

/-- Canonical equivalence sending `false ↦ 0` and `true ↦ 1` in `ZMod 2`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

/-- Canonical equivalence sending `0 ↦ 0` and `1 ↦ 1` between `Fin 2` and `ZMod 2`. -/
def fin2EquivZMod2 : Fin 2 ≃ ZMod 2 where
  toFun k := (k.val : ZMod 2)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Canonical equivalence sending `0 ↦ false` and `1 ↦ true` between `Fin 2` and `Bool`. -/
def fin2EquivBool : Fin 2 ≃ Bool where
  toFun k := decide (k = 1)
  invFun b := if b then 1 else 0
  left_inv k := by fin_cases k <;> decide
  right_inv b := by cases b <;> decide

/-- `boolEquivZMod2` sends `false` to `0`. -/
@[simp] theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := rfl

/-- `boolEquivZMod2` sends `true` to `1`. -/
@[simp] theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := rfl

/-- `boolEquivZMod2` transports Boolean negation to addition of `1` modulo two. -/
@[simp] theorem boolEquivZMod2_not (b : Bool) :
    boolEquivZMod2 (!b) = boolEquivZMod2 b + 1 := by
  cases b <;> decide

/-- `boolEquivZMod2` transports Boolean XOR to addition in `ZMod 2`. -/
@[simp] theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Pointwise equivalence between Boolean wire assignments and `ZMod 2` wire assignments. -/
def wireBoolEquivZMod2 (ι : Type*) : (ι → Bool) ≃ (ι → ZMod 2) :=
  Equiv.piCongrRight fun _ => boolEquivZMod2

/-- Pointwise equivalence between `Fin 2` wire assignments and `ZMod 2` wire assignments. -/
def wireFin2EquivZMod2 (ι : Type*) : (ι → Fin 2) ≃ (ι → ZMod 2) :=
  Equiv.piCongrRight fun _ => fin2EquivZMod2

/-- Pointwise equivalence between `Fin 2` wire assignments and Boolean wire assignments. -/
def wireFin2EquivBool (ι : Type*) : (ι → Fin 2) ≃ (ι → Bool) :=
  Equiv.piCongrRight fun _ => fin2EquivBool

/-- Flipping one wire in `ι → Bool` corresponds under `wireBoolEquivZMod2` to adding a basis
vector `Pi.single i 1` in `ι → ZMod 2`. -/
theorem wireBoolEquivZMod2_update_not {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) :
    wireBoolEquivZMod2 ι (Function.update x i (!x i)) =
      wireBoolEquivZMod2 ι x + Pi.single i (1 : ZMod 2) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [wireBoolEquivZMod2, Pi.single_eq_same]
  · simp [wireBoolEquivZMod2, hj, Pi.single_eq_of_ne]

/-- Transport a square matrix across an equivalence of finite index types. -/
def reindexMatrix {I J R : Type*} (e : I ≃ J) (A : Matrix I I R) : Matrix J J R :=
  Matrix.reindex e e A

/-- Entrywise evaluation of `reindexMatrix`. -/
@[simp] theorem reindexMatrix_apply {I J R : Type*} (e : I ≃ J) (A : Matrix I I R) (i j : J) :
    reindexMatrix e A i j = A (e.symm i) (e.symm j) := rfl

/-- Applying the inverse equivalence recovers the original matrix. -/
@[simp] theorem reindexMatrix_symm_reindexMatrix {I J R : Type*} (e : I ≃ J) (A : Matrix I I R) :
    reindexMatrix e.symm (reindexMatrix e A) = A := by
  ext i j
  simp [reindexMatrix]

/-- Applying an equivalence after its inverse recovers the matrix. -/
@[simp] theorem reindexMatrix_reindexMatrix_symm {I J R : Type*} (e : I ≃ J) (A : Matrix J J R) :
    reindexMatrix e (reindexMatrix e.symm A) = A := by
  ext i j
  simp [reindexMatrix]

/-- `reindexMatrix` preserves the zero matrix. -/
@[simp] theorem reindexMatrix_zero {I J R : Type*} [Zero R] (e : I ≃ J) :
    reindexMatrix e (0 : Matrix I I R) = 0 := by
  ext i j
  simp [reindexMatrix]

/-- `reindexMatrix` preserves the identity matrix. -/
@[simp] theorem reindexMatrix_one {I J R : Type*} [DecidableEq I] [DecidableEq J]
    [Zero R] [One R] (e : I ≃ J) :
    reindexMatrix e (1 : Matrix I I R) = 1 := by
  ext i j
  simp [reindexMatrix, Matrix.one_apply]

/-- `reindexMatrix` preserves matrix addition. -/
@[simp] theorem reindexMatrix_add {I J R : Type*} [Add R] (e : I ≃ J) (A B : Matrix I I R) :
    reindexMatrix e (A + B) = reindexMatrix e A + reindexMatrix e B := by
  ext i j
  simp [reindexMatrix]

/-- `reindexMatrix` preserves scalar multiplication. -/
@[simp] theorem reindexMatrix_smul {I J S R : Type*} [SMul S R] (e : I ≃ J)
    (c : S) (A : Matrix I I R) :
    reindexMatrix e (c • A) = c • reindexMatrix e A := by
  ext i j
  simp [reindexMatrix]

/-- `reindexMatrix` preserves matrix multiplication. -/
@[simp] theorem reindexMatrix_mul {I J R : Type*} [Fintype I] [Fintype J] [NonUnitalNonAssocSemiring R]
    (e : I ≃ J) (A B : Matrix I I R) :
    reindexMatrix e (A * B) = reindexMatrix e A * reindexMatrix e B := by
  simp [reindexMatrix]

/-- `reindexMatrix` preserves conjugate transpose. -/
@[simp] theorem reindexMatrix_conjTranspose {I J R : Type*} [Star R] (e : I ≃ J)
    (A : Matrix I I R) :
    (reindexMatrix e A)ᴴ = reindexMatrix e Aᴴ := by
  ext i j
  simp [reindexMatrix, Matrix.conjTranspose_apply]

/-- `reindexMatrix` preserves the trace. -/
@[simp] theorem reindexMatrix_trace {I J R : Type*} [Fintype I] [Fintype J] [AddCommMonoid R]
    (e : I ≃ J) (A : Matrix I I R) :
    (reindexMatrix e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindexMatrix_apply]
  exact Fintype.sum_equiv e.symm (fun j => A (e.symm j) (e.symm j)) (fun i => A i i) (fun _ => rfl)

/-- `reindexMatrix` transports diagonal matrices by precomposing with `e.symm`. -/
@[simp] theorem reindexMatrix_diagonal {I J R : Type*} [DecidableEq I] [DecidableEq J] [Zero R]
    (e : I ≃ J) (d : I → R) :
    reindexMatrix e (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [reindexMatrix, Matrix.diagonal]
  · have hs : e.symm i ≠ e.symm j := fun h' => h (e.symm.injective h')
    simp [reindexMatrix, Matrix.diagonal, h, hs]

/-- `reindexMatrix` preserves membership in the unitary group. -/
theorem reindexMatrix_mem_unitaryGroup {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    reindexMatrix e U ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, reindexMatrix_conjTranspose, ← reindexMatrix_mul,
    ← Matrix.star_eq_conjTranspose, hU, reindexMatrix_one]

/-- `reindexMatrix` preserves positive semidefiniteness. -/
theorem reindexMatrix_posSemidef {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    (reindexMatrix e A).PosSemidef := by
  simpa [reindexMatrix, Matrix.reindex_apply] using hA.submatrix e.symm

/-- Two square matrices commute if and only if their reindexed counterparts commute. -/
theorem reindexMatrix_comm_iff {I J R : Type*} [Fintype I] [Fintype J] [NonUnitalNonAssocSemiring R]
    (e : I ≃ J) (A B : Matrix I I R) :
    A * B = B * A ↔ reindexMatrix e A * reindexMatrix e B = reindexMatrix e B * reindexMatrix e A := by
  constructor
  · intro h
    rw [← reindexMatrix_mul, ← reindexMatrix_mul, h]
  · intro h
    have h' : reindexMatrix e (A * B) = reindexMatrix e (B * A) := by
      simpa only [reindexMatrix_mul] using h
    have h'' := congrArg (reindexMatrix e.symm) h'
    simpa only [reindexMatrix_symm_reindexMatrix] using h''

/-- A square matrix is a scalar multiple of the identity if and only if its reindexed matrix is. -/
theorem reindexMatrix_eq_scalar_iff {I J R : Type*} [DecidableEq I] [DecidableEq J] [Semiring R]
    (e : I ≃ J) (A : Matrix I I R) (c : R) :
    A = c • (1 : Matrix I I R) ↔ reindexMatrix e A = c • (1 : Matrix J J R) := by
  constructor
  · intro h
    rw [h, reindexMatrix_smul, reindexMatrix_one]
  · intro h
    have h' := congrArg (reindexMatrix e.symm) h
    simpa only [reindexMatrix_symm_reindexMatrix, reindexMatrix_smul, reindexMatrix_one] using h'

end Qatlib.Foundations.PureStateMath.BitCarriers
