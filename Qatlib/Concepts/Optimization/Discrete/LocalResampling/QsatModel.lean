/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Prod

/-!
# Local projectors on overlapping qubit registers

The global computational basis remembers every bit. Each local projector
acts on its own support, and the lift acts by the identity on the other
qubits. The lifts are positive semidefinite idempotents, and the kernel
of their sum is their common kernel. The bounds in the promise record
measure local rank, support size, and overlap degree. A local-lemma
satisfiability theorem requires a separate argument.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Qatlib.Concepts.LocalResampling

/-- Computational basis of a register with `n` qubits. -/
abbrev QubitBasis (n : ℕ) := Fin n → Bool

/-- Computational basis on a specified local support. -/
abbrev LocalQubitBasis {n : ℕ} (support : Finset (Fin n)) := ↥support → Bool

/-- Computational basis on the complement of a local support. -/
abbrev SpectatorQubitBasis {n : ℕ} (support : Finset (Fin n)) :=
  { i : Fin n // i ∉ support } → Bool

/-- Restrict each global assignment to the support and its complement. -/
def splitQubitBasis {n : ℕ} (support : Finset (Fin n)) :
    QubitBasis n ≃ LocalQubitBasis support × SpectatorQubitBasis support :=
  Equiv.piEquivPiSubtypeProd (· ∈ support) (fun _ => Bool)

/-- A register with `n` qubits has `2^n` computational basis vectors. -/
theorem card_qubitBasis (n : ℕ) : Fintype.card (QubitBasis n) = 2 ^ n := by
  simp [QubitBasis]

/-- The local computational dimension depends only on the size of the support. -/
theorem card_localQubitBasis {n : ℕ} (support : Finset (Fin n)) :
    Fintype.card (LocalQubitBasis support) = 2 ^ support.card := by
  simp [LocalQubitBasis]

/-- An operator on a local support tensored with identity on the other qubits. -/
def liftQubitOperator {n : ℕ} (support : Finset (Fin n))
    (P : Matrix (LocalQubitBasis support) (LocalQubitBasis support) ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (P ⊗ₖ (1 : Matrix (SpectatorQubitBasis support) (SpectatorQubitBasis support) ℂ)).submatrix
    (splitQubitBasis support) (splitQubitBasis support)

/-- The lift cannot connect assignments that differ on a spectator qubit. -/
theorem liftQubitOperator_apply_of_not_mem {n : ℕ} (support : Finset (Fin n))
    (P : Matrix (LocalQubitBasis support) (LocalQubitBasis support) ℂ)
    {x y : QubitBasis n} {i : Fin n} (hi : i ∉ support) (hxy : x i ≠ y i) :
    liftQubitOperator support P x y = 0 := by
  have hs : (splitQubitBasis support x).2 ≠ (splitQubitBasis support y).2 :=
    fun h => hxy (congrFun h ⟨i, hi⟩)
  simp only [liftQubitOperator, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply_ne hs, mul_zero]

/-- A fixed spectator block recovers the entire local matrix, so its rank is a lower bound. -/
theorem rank_le_rank_liftQubitOperator {n : ℕ} (support : Finset (Fin n))
    (P : Matrix (LocalQubitBasis support) (LocalQubitBasis support) ℂ) :
    P.rank ≤ (liftQubitOperator support P).rank := by
  let embed : LocalQubitBasis support → QubitBasis n :=
    fun x => (splitQubitBasis support).symm (x, fun _ => false)
  have he (x : LocalQubitBasis support) : splitQubitBasis support (embed x) =
      (x, fun _ => false) := (splitQubitBasis support).apply_symm_apply _
  have hblock : (liftQubitOperator support P).submatrix embed embed = P := by
    apply Matrix.ext
    intro x y
    simp only [liftQubitOperator, Matrix.submatrix_apply, he, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one]
  exact (congrArg Matrix.rank hblock.symm).le.trans
    (Matrix.rank_submatrix_le (liftQubitOperator support P) embed embed)

/-- A forbidden subspace acts by an orthogonal projection on its support. -/
structure QsatLocalProjector (n : ℕ) where
  /-- Qubits on which the constraint acts. -/
  support : Finset (Fin n)
  /-- Matrix of the projection onto the forbidden subspace. -/
  projector : Matrix (LocalQubitBasis support) (LocalQubitBasis support) ℂ
  /-- The local projection is Hermitian. -/
  hermitian : projector.IsHermitian
  /-- The local projection is idempotent. -/
  idempotent : projector * projector = projector

/-- The QSAT constraint acting on the entire register. -/
def QsatLocalProjector.globalOperator {n : ℕ} (q : QsatLocalProjector n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  liftQubitOperator q.support q.projector

/-- The global constraint is positive semidefinite. -/
theorem QsatLocalProjector.globalOperator_posSemidef {n : ℕ} (q : QsatLocalProjector n) :
    q.globalOperator.PosSemidef := by
  have hP := Matrix.posSemidef_self_mul_conjTranspose q.projector
  rw [q.hermitian.eq, q.idempotent] at hP
  exact (hP.kronecker Matrix.PosSemidef.one).submatrix (splitQubitBasis q.support)

/-- The global constraint is still idempotent after lifting. -/
theorem QsatLocalProjector.globalOperator_idempotent {n : ℕ} (q : QsatLocalProjector n) :
    q.globalOperator * q.globalOperator = q.globalOperator := by
  unfold QsatLocalProjector.globalOperator liftQubitOperator
  rw [Matrix.submatrix_mul_equiv _ _ _ (splitQubitBasis q.support),
    ← Matrix.mul_kronecker_mul, q.idempotent, one_mul]

/-- Other constraints sharing at least one qubit with the specified constraint. -/
def qsatOverlapNeighbors {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (qs : I → QsatLocalProjector n) (i : I) : Finset I :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (qs i).support (qs j).support)

/-- The overlap graph is computed from actual distinct supports with a common qubit. -/
theorem mem_qsatOverlapNeighbors {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (qs : I → QsatLocalProjector n) (i j : I) :
    j ∈ qsatOverlapNeighbors qs i ↔ j ≠ i ∧ ¬ Disjoint (qs i).support (qs j).support := by
  simp [qsatOverlapNeighbors]

/-- The closed overlap neighborhood includes the constraint itself. -/
def qsatClosedOverlapNeighbors {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (qs : I → QsatLocalProjector n) (i : I) : Finset I :=
  insert i (qsatOverlapNeighbors qs i)

/-- The closed overlap neighborhood contains exactly one extra constraint. -/
theorem card_qsatClosedOverlapNeighbors {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (qs : I → QsatLocalProjector n) (i : I) :
    (qsatClosedOverlapNeighbors qs i).card = (qsatOverlapNeighbors qs i).card + 1 := by
  exact Finset.card_insert_of_notMem (by simp [mem_qsatOverlapNeighbors])

/-- Bounds in a QSAT promise, with rank measured on each local support. -/
def QsatLocalBounds {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (qs : I → QsatLocalProjector n) (supportBound rankBound degreeBound : ℕ) : Prop :=
  ∀ i, (qs i).support.card ≤ supportBound ∧ (qs i).projector.rank ≤ rankBound ∧
    (qsatOverlapNeighbors qs i).card ≤ degreeBound

/-- A satisfying state is a nonzero vector killed by every lifted projector. -/
def QsatSatisfiable {n : ℕ} {I : Type*} (qs : I → QsatLocalProjector n) : Prop :=
  ∃ x : QubitBasis n → ℂ, x ≠ 0 ∧ ∀ i, (qs i).globalOperator *ᵥ x = 0

/-- The kernel of the sum of the global projectors is their common kernel. -/
theorem qsat_sum_mulVec_eq_zero_iff {n : ℕ} {I : Type*} [Fintype I]
    (qs : I → QsatLocalProjector n) (x : QubitBasis n → ℂ) :
    (∑ i, (qs i).globalOperator) *ᵥ x = 0 ↔ ∀ i, (qs i).globalOperator *ᵥ x = 0 := by
  constructor
  · intro hx i
    have hsum : (∑ j, star x ⬝ᵥ ((qs j).globalOperator *ᵥ x)) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hx, dotProduct_zero]
    have hterms := (Fintype.sum_eq_zero_iff_of_nonneg
      (fun j => (qs j).globalOperator_posSemidef.dotProduct_mulVec_nonneg x)).mp hsum
    exact (qs i).globalOperator_posSemidef.dotProduct_mulVec_zero_iff.mp (congrFun hterms i)
  · intro h
    simp only [Matrix.sum_mulVec, h, Finset.sum_const_zero]

/-- A QSAT instance is satisfiable exactly when its total constraint has nontrivial kernel. -/
theorem qsat_satisfiable_iff_sum_has_kernel {n : ℕ} {I : Type*} [Fintype I]
    (qs : I → QsatLocalProjector n) :
    QsatSatisfiable qs ↔ ∃ x : QubitBasis n → ℂ, x ≠ 0 ∧
      (∑ i, (qs i).globalOperator) *ᵥ x = 0 := by
  simp only [QsatSatisfiable, qsat_sum_mulVec_eq_zero_iff]

end Qatlib.Concepts.LocalResampling
