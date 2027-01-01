/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary
public import Qatlib.Papers.GroundDBrak24.MainResults.DoiOddLayer
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Qatlib.Papers.QBoltzmann16.MainResults.SemiRestricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-qubit interactions in the XXZ and Ising chains

Appendix X of [GroundDBrak24] calls for three controlled NOT gates per
two-qubit XXZ factor. We construct an exact factorization for every
anisotropy. A controlled phase and the adjoining controlled NOT combine
into one controlled NOT with local phase gates. An additional phase on
the control retains equality as matrices.

The transverse-field and diagonal Ising factors in Eqs. (58) and (60)
need just the two controlled NOT gates surrounding a local rotation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.BondMatrices

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

/-- A one-qubit matrix in computational order. -/
abbrev Qubit := Matrix Bool Bool ℂ

/-- The bond is ordered with the control qubit first. -/
abbrev Bond := Matrix (Bool × Bool) (Bool × Bool) ℂ

/-- Extend a single-qubit matrix on the first wire. -/
def first (A : Qubit) : Bond := A ⊗ₖ (1 : Qubit)

/-- Extend a single-qubit matrix on the second wire. -/
def second (A : Qubit) : Bond := (1 : Qubit) ⊗ₖ A

/-- A controlled Z reverses the sign of the `11` component. -/
def cz : Bond := diagonal fun p => if p.1 && p.2 then -1 else 1

/-- An XXZ bond with arbitrary real anisotropy. Taking `Δ=1` gives Eqs. (47)–(48). -/
def xxz (Δ : ℝ) : Bond :=
  PauliX ⊗ₖ PauliX + pauliYBool ⊗ₖ pauliYBool + (Δ : ℂ) • (PauliZ ⊗ₖ PauliZ)

/-- A transverse-field Ising interaction as in Eq. (57). -/
def transverse (B : ℝ) : Bond :=
  PauliX ⊗ₖ PauliX + (B : ℂ) • first PauliZ

/-- The two single-wire factors act independently on the two tensor components. -/
theorem first_mul_second (A B : Qubit) : first A * second B = A ⊗ₖ B := by
  rw [first, second, ← mul_kronecker_mul, mul_one, one_mul]

/-- The old finite-index two-site Hamiltonian is this bond with equal couplings. -/
theorem xxz_eq_source :
    BornBridge.relabelGate (boolEquivFin2.prodCongr boolEquivFin2) (xxz 1) = doiXXZBond := by
  have hf (A : Qubit) :
      BornBridge.relabelGate (boolEquivFin2.prodCongr boolEquivFin2) (A ⊗ₖ A) =
        toFinGate A ⊗ₖ toFinGate A := by
    rw [toFinGate_eq_relabel]
    exact relabel_tensor _ _ A A
  have hx : toFinGate PauliX = Qatlib.Concepts.ChannelTheory.Stinespring.pauliX := pauliFin_legacy.1
  have hy : toFinGate pauliYBool = Qatlib.Concepts.ChannelTheory.Stinespring.pauliY := pauliFin_legacy.2.1
  have hz : toFinGate PauliZ = Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ := pauliFin_legacy.2.2
  have hadd (A B : Bond) :
      BornBridge.relabelGate (boolEquivFin2.prodCongr boolEquivFin2) (A + B) =
        BornBridge.relabelGate (boolEquivFin2.prodCongr boolEquivFin2) A +
          BornBridge.relabelGate (boolEquivFin2.prodCongr boolEquivFin2) B := rfl
  rw [xxz, Complex.ofReal_one, one_smul, hadd, hadd, hf, hf, hf, hx, hy, hz]
  rfl

/-- A real XXZ coupling defines a Hermitian Hamiltonian. -/
theorem xxz_hermitian (Δ : ℝ) : (xxz Δ).IsHermitian := by
  change (xxz Δ)ᴴ = xxz Δ
  have hx : PauliXᴴ = PauliX := pauli_adjoint 1
  have hy : pauliYBoolᴴ = pauliYBool := pauli_adjoint 2
  rw [xxz, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker, hx, hy,
    pauliZ_conjTranspose, Complex.star_def, Complex.conj_ofReal]

/-- Applying controlled NOT twice restores both bits. -/
theorem cnot_square : CNOT * CNOT = 1 :=
  permMatrix_mul_self cnotFlip_involutive

private theorem cnot_entry (M : Bond) (x y : Bool × Bool) :
    (CNOT * M * CNOT) x y = M (cnotFlip x) (cnotFlip y) := by
  have he (z : Bool × Bool) : x = cnotFlip z ↔ cnotFlip x = z :=
    ⟨fun h => by rw [h, cnotFlip_involutive z],
      fun h => by rw [← h, cnotFlip_involutive x]⟩
  simp [CNOT, Matrix.mul_apply, permMatrix, he]

private theorem cx_first_x :
    CNOT * first PauliX * CNOT = PauliX ⊗ₖ PauliX := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_entry]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [first, cnotFlip, PauliX, permMatrix]

private theorem cx_first_z : CNOT * first PauliZ * CNOT = first PauliZ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_entry]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [first, cnotFlip, PauliZ]

private theorem cx_second_z :
    CNOT * second PauliZ * CNOT = PauliZ ⊗ₖ PauliZ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_entry]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [second, cnotFlip, PauliZ]

/-- Controlled Z is an involution. -/
theorem cz_square : cz * cz = 1 := by
  rw [cz, diagonal_mul_diagonal]
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp

private theorem cx_cz_first_x :
    (CNOT * cz) * first PauliX * (cz * CNOT) = -(pauliYBool ⊗ₖ pauliYBool) := by
  have he : (CNOT * cz) * first PauliX * (cz * CNOT) =
      CNOT * (cz * first PauliX * cz) * CNOT := by simp only [mul_assoc]
  rw [he]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_entry, cz, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [first, cnotFlip, PauliX, permMatrix, pauliYBool]

/-- A Hadamard on the target before and after CNOT implements controlled Z. -/
theorem cz_from_cnot :
    second Hadamard * CNOT * second Hadamard = cz := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [second, Hadamard, CNOT, permMatrix, cnotFlip, cz,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] <;>
    ring_nf <;> norm_num [sqrt2_sq]

/-- The consecutive controlled NOT and controlled Z reduce to a single
controlled NOT and three local phases, including a phase on the control. -/
theorem fuse_cz_cnot :
    cz * CNOT = second phaseS * CNOT * second phaseSᴴ * first phaseS := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [cz, second, first, phaseS, CNOT, permMatrix, cnotFlip, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.one_apply]


private theorem evolution_conjugate (A U V : Bond) (huv : U * V = 1) (hvu : V * U = 1)
    (t : ℝ) :
    HamiltonianEvolution (U * A * V) t = U * HamiltonianEvolution A t * V := by
  have hu : IsUnit U := ⟨⟨U, V, huv, hvu⟩, rfl⟩
  have h := Matrix.exp_conj U ((-Complex.I * (t : ℂ)) • A) hu
  rw [Matrix.inv_eq_left_inv hvu, mul_smul_comm, smul_mul_assoc] at h
  exact h

private theorem evolution_tensor (A B : Qubit) (t : ℝ) :
    HamiltonianEvolution (first A + second B) t =
      HamiltonianEvolution A t ⊗ₖ HamiltonianEvolution B t := by
  rw [HamiltonianEvolution, first, second, smul_add, ← smul_kronecker, ← kronecker_smul]
  exact Qatlib.Papers.QBoltzmann16.MainResults.SemiRestricted.exp_tensor_add _ _

private theorem evolution_first (A : Qubit) (t : ℝ) :
    HamiltonianEvolution (first A) t = first (HamiltonianEvolution A t) := by
  have h0 : HamiltonianEvolution (0 : Qubit) t = 1 := by
    rw [HamiltonianEvolution, smul_zero, NormedSpace.exp_zero]
  simpa only [first, second, kronecker_zero, add_zero, h0] using evolution_tensor A 0 t

private theorem evolution_second (A : Qubit) (t : ℝ) :
    HamiltonianEvolution (second A) t = second (HamiltonianEvolution A t) := by
  have h0 : HamiltonianEvolution (0 : Qubit) t = 1 := by
    rw [HamiltonianEvolution, smul_zero, NormedSpace.exp_zero]
  simpa only [first, second, zero_kronecker, zero_add, h0] using evolution_tensor 0 A t

/-- The one-qubit field Hamiltonian in Eq. (58) is Hermitian at every real field. -/
theorem field_hermitian (B : ℝ) : (PauliX + (B : ℂ) • PauliZ).IsHermitian := by
  have hx : PauliX.IsHermitian := pauli_adjoint 1
  have hz : PauliZ.IsHermitian := pauliZ_conjTranspose
  exact hx.add (hz.smul (by simp [IsSelfAdjoint]))

/-- Equations (57) and (58). Two controlled NOT gates surround the
single-qubit evolution by `X + B Z` on the control. -/
theorem transverse_evolution (B t : ℝ) :
    HamiltonianEvolution (transverse B) t =
      CNOT * first (HamiltonianEvolution (PauliX + (B : ℂ) • PauliZ) t) * CNOT := by
  have hi : transverse B = CNOT * first (PauliX + (B : ℂ) • PauliZ) * CNOT := by
    have h : first (PauliX + (B : ℂ) • PauliZ) =
        first PauliX + (B : ℂ) • first PauliZ := by
      rw [first, add_kronecker, smul_kronecker]
      rfl
    rw [h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, cx_first_x, cx_first_z]
    rfl
  rw [hi, evolution_conjugate _ _ _ cnot_square cnot_square, evolution_first]

/-- Equation (60). Two controlled NOT gates surround the single-qubit
`Z` evolution on the target. -/
theorem zz_evolution (t : ℝ) :
    HamiltonianEvolution (PauliZ ⊗ₖ PauliZ) t =
      CNOT * second (HamiltonianEvolution PauliZ t) * CNOT := by
  rw [← cx_second_z, evolution_conjugate _ _ _ cnot_square cnot_square, evolution_second]

private theorem double_pauli_commute {A B : Qubit} (h : A * B = -(B * A)) :
    Commute (A ⊗ₖ A) (B ⊗ₖ B) := by
  change (A ⊗ₖ A) * (B ⊗ₖ B) = (B ⊗ₖ B) * (A ⊗ₖ A)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp

private theorem xx_zz_commute_yy (Δ : ℝ) :
    Commute (PauliX ⊗ₖ PauliX + (Δ : ℂ) • (PauliZ ⊗ₖ PauliZ))
      (pauliYBool ⊗ₖ pauliYBool) := by
  have hx : PauliX * pauliYBool = -(pauliYBool * PauliX) := by
    ext i j
    cases i <;> cases j <;> simp [PauliX, pauliYBool, permMatrix, Matrix.mul_apply]
  have hz : PauliZ * pauliYBool = -(pauliYBool * PauliZ) := by
    ext i j
    cases i <;> cases j <;> simp [PauliZ, pauliYBool, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact (double_pauli_commute hx).add_left ((double_pauli_commute hz).smul_left _)

private theorem xx_zz_evolution (Δ t : ℝ) :
    HamiltonianEvolution (PauliX ⊗ₖ PauliX + (Δ : ℂ) • (PauliZ ⊗ₖ PauliZ)) t =
      CNOT * (HamiltonianEvolution PauliX t ⊗ₖ
        HamiltonianEvolution ((Δ : ℂ) • PauliZ) t) * CNOT := by
  have hi : PauliX ⊗ₖ PauliX + (Δ : ℂ) • (PauliZ ⊗ₖ PauliZ) =
      CNOT * (first PauliX + second ((Δ : ℂ) • PauliZ)) * CNOT := by
    rw [show second ((Δ : ℂ) • PauliZ) = (Δ : ℂ) • second PauliZ from kronecker_smul _ _ _,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, cx_first_x, cx_second_z]
  rw [hi, evolution_conjugate _ _ _ cnot_square cnot_square, evolution_tensor]

private theorem yy_evolution (t : ℝ) :
    HamiltonianEvolution (pauliYBool ⊗ₖ pauliYBool) t =
      (CNOT * cz) * first (HamiltonianEvolution PauliX (-t)) * (cz * CNOT) := by
  have hv : CNOT * cz * (cz * CNOT) = 1 := by
    rw [mul_assoc, ← mul_assoc cz, cz_square, one_mul, cnot_square]
  have hu : cz * CNOT * (CNOT * cz) = 1 := by
    rw [mul_assoc, ← mul_assoc CNOT, cnot_square, one_mul, cz_square]
  rw [← evolution_first, ← evolution_conjugate _ _ _ hv hu, cx_cz_first_x]
  simp only [HamiltonianEvolution, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg]

/-- An exact XXZ bond evolution with three controlled NOT gates. The middle
one implements controlled Z via Hadamard gates. The final three phase gates
account for the fusion of the adjacent controlled operations. -/
theorem xxz_evolution (Δ t : ℝ) :
    HamiltonianEvolution (xxz Δ) t =
      CNOT * (HamiltonianEvolution PauliX t ⊗ₖ HamiltonianEvolution ((Δ : ℂ) • PauliZ) t) *
        cz * first (HamiltonianEvolution PauliX (-t)) *
        (second phaseS * CNOT * second phaseSᴴ * first phaseS) := by
  have hsplit : HamiltonianEvolution (xxz Δ) t =
      HamiltonianEvolution (PauliX ⊗ₖ PauliX + (Δ : ℂ) • (PauliZ ⊗ₖ PauliZ)) t *
        HamiltonianEvolution (pauliYBool ⊗ₖ pauliYBool) t := by
    rw [xxz, add_right_comm]
    unfold HamiltonianEvolution
    rw [smul_add, Matrix.exp_add_of_commute _ _
      (((xx_zz_commute_yy Δ).smul_left _).smul_right _)]
  rw [hsplit, xx_zz_evolution, yy_evolution, ← fuse_cz_cnot]
  rw [mul_assoc _ CNOT, ← mul_assoc CNOT, ← mul_assoc CNOT, ← mul_assoc CNOT,
    cnot_square, one_mul]
  simp only [mul_assoc]

end Qatlib.Papers.GroundDBrak24.MainResults.BondMatrices
