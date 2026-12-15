/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.FermionAlgebra.CarJordanWigner.Fermion
public import Qatlib.Concepts.Linear.Access.BlockEncoding.Basic
import Mathlib.Tactic.Abel

/-!
# Particle-number blocks of finite electronic Hamiltonians

The existing occupation-basis Jordan--Wigner operators define balanced
one-body and two-body monomials. Their number commutators prove exact sector
invariance. Hermitian coefficient grouping preserves the same sectors,
and each sector has a norm bound from the supplied finite coefficients.
-/

@[expose] public section

namespace Qatlib.Concepts.ChemTrotter.FermionModel

open Matrix
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open Qatlib.Foundations.PureStateMath (Reg)
open scoped BigOperators Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Number of occupied modes in a Fock-basis vector. -/
def occupiedModes (x : Reg n) : ℕ := ∑ i : Fin n, if x i then 1 else 0

/-- The total particle number is the sum of the Jordan--Wigner occupation operators. -/
def particleNumber (n : ℕ) : Matrix (Reg n) (Reg n) ℂ := ∑ i : Fin n, numberOp i

/-- Total particle number is diagonal in the occupation basis. -/
theorem particle_number_diagonal (n : ℕ) :
    particleNumber n = diagonal (fun x : Reg n => (occupiedModes x : ℂ)) := by
  classical
  ext x y
  by_cases he : x = y
  · subst y
    simp [particleNumber, numberOp, occupiedModes, Matrix.sum_apply]
  · simp [particleNumber, numberOp, Matrix.sum_apply, he, Ne.symm he]

/-- The total particle number is Hermitian. -/
theorem particle_number_adjoint (n : ℕ) : (particleNumber n)ᴴ = particleNumber n := by
  rw [particle_number_diagonal, Matrix.diagonal_conjTranspose]
  simp

/-- Each local number commutator with a creation operator has the Kronecker mode factor. -/
theorem occupation_creation_commutator (i j : Fin n) :
    numberOp i * creation j = creation j * numberOp i + if i = j then creation j else 0 := by
  have hcar := (g1 n).1 i j
  have ha : annihilation i * creation j =
      (if i = j then 1 else 0) - creation j * annihilation i := eq_sub_of_add_eq hcar.1
  have hc : creation i * creation j = -(creation j * creation i) :=
    eq_neg_of_add_eq_zero_left hcar.2.2
  rw [numberOp_eq, Matrix.mul_assoc, ha, mul_sub, ← Matrix.mul_assoc, hc, neg_mul, sub_neg_eq_add,
    ← Matrix.mul_assoc]
  by_cases h : i = j
  · subst j
    simp [add_comm]
  · simp [h]

/-- An operator shifts particle number by the indicated scalar commutator. -/
def HasNumberShift (d : ℂ) (A : Matrix (Reg n) (Reg n) ℂ) : Prop :=
  particleNumber n * A = A * particleNumber n + d • A

/-- Creation raises the particle number by one. -/
theorem creation_number_shift (j : Fin n) : HasNumberShift 1 (creation j) := by
  unfold HasNumberShift particleNumber
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [occupation_creation_commutator, Finset.sum_add_distrib, one_smul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]

/-- The adjoint operator lowers the particle number by one. -/
theorem annihilation_number_shift (j : Fin n) : HasNumberShift (-1) (annihilation j) := by
  have h := congrArg (fun A : Matrix (Reg n) (Reg n) ℂ => Aᴴ) (creation_number_shift j)
  change (particleNumber n * creation j)ᴴ =
    (creation j * particleNumber n + (1 : ℂ) • creation j)ᴴ at h
  rw [one_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    particle_number_adjoint, creation_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  unfold HasNumberShift
  rw [neg_one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact h.symm

/-- Composing operators adds the shifts of their particle number. -/
theorem number_shift_mul {d e : ℂ} {A B : Matrix (Reg n) (Reg n) ℂ}
    (ha : HasNumberShift d A) (hb : HasNumberShift e B) : HasNumberShift (d + e) (A * B) := by
  unfold HasNumberShift at ha hb ⊢
  rw [← Matrix.mul_assoc, ha, add_mul, Matrix.mul_assoc, hb, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, add_smul]
  simp only [Matrix.mul_assoc]
  abel

/-- A one-body term creates in its first mode and annihilates in its second. -/
def oneBodyTerm (p : Fin n × Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  creation p.1 * annihilation p.2

/-- A two-body term annihilates the second pair in order and creates the first pair. -/
def twoBodyTerm (p : (Fin n × Fin n) × (Fin n × Fin n)) : Matrix (Reg n) (Reg n) ℂ :=
  creation p.1.1 * creation p.1.2 * annihilation p.2.2 * annihilation p.2.1

/-- A one-body term conserves the particle number. -/
theorem one_body_conserves_number (p : Fin n × Fin n) :
    particleNumber n * oneBodyTerm p = oneBodyTerm p * particleNumber n := by
  have h := number_shift_mul (creation_number_shift p.1) (annihilation_number_shift p.2)
  simpa [HasNumberShift, oneBodyTerm] using h

/-- A two-body term conserves the particle number. -/
theorem two_body_conserves_number (p : (Fin n × Fin n) × (Fin n × Fin n)) :
    particleNumber n * twoBodyTerm p = twoBodyTerm p * particleNumber n := by
  have h := number_shift_mul (number_shift_mul (number_shift_mul
    (creation_number_shift p.1.1) (creation_number_shift p.1.2))
    (annihilation_number_shift p.2.2)) (annihilation_number_shift p.2.1)
  simpa [HasNumberShift, twoBodyTerm] using h

/-- A single-mode annihilation operator is a contraction. -/
theorem annihilation_norm_le_one (i : Fin n) : ‖annihilation i‖ ≤ 1 := by
  have hd : numberOp i = diagonal (fun x : Reg n => if x i then (1 : ℂ) else 0) := by
    classical
    ext y x
    by_cases he : x = y
    · subst y
      simp [numberOp]
    · simp [numberOp, he, Ne.symm he]
  have hn : ‖numberOp i‖ ≤ 1 := by
    rw [hd, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro x
    cases x i <;> simp
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self (annihilation i)
  rw [← creation_eq_conjTranspose, ← numberOp_eq] at hs
  nlinarith [norm_nonneg (annihilation i)]

/-- Creation is a contraction by the adjoint operator-norm identity. -/
theorem creation_norm_le_one (i : Fin n) : ‖creation i‖ ≤ 1 := by
  rw [creation_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  exact annihilation_norm_le_one i

/-- A product of two contractions is a contraction in the Euclidean operator norm. -/
theorem fermion_product_norm_le_one {A B : Matrix (Reg n) (Reg n) ℂ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (Matrix.l2_opNorm_mul A B).trans (by simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one)

/-- The finite coefficient sum before taking its Hermitian part. -/
noncomputable def rawElectronicHamiltonian (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  (∑ p, h p • oneBodyTerm p) + ∑ p, (g p / 2) • twoBodyTerm p

/-- Hermitian grouping of the supplied one-body and two-body coefficient terms. -/
noncomputable def electronicHamiltonian (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  (1 / 2 : ℂ) • (rawElectronicHamiltonian h g + (rawElectronicHamiltonian h g)ᴴ)

/-- The grouped electronic Hamiltonian is Hermitian for all finite coefficients. -/
theorem electronic_hamiltonian_adjoint (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ) :
    (electronicHamiltonian h g)ᴴ = electronicHamiltonian h g := by
  simp [electronicHamiltonian, add_comm]

/-- Hermitian grouping preserves exact commutation with the total particle number. -/
theorem electronic_hamiltonian_conserves_number (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ) :
    particleNumber n * electronicHamiltonian h g = electronicHamiltonian h g * particleNumber n := by
  let N := particleNumber n
  let H := rawElectronicHamiltonian h g
  have hraw : N * H = H * N := by
    simp only [N, H, rawElectronicHamiltonian, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, one_body_conserves_number, two_body_conserves_number]
  have hadj : N * Hᴴ = Hᴴ * N := by
    have hh := congrArg (fun A : Matrix (Reg n) (Reg n) ℂ => Aᴴ) hraw
    change (N * H)ᴴ = (H * N)ᴴ at hh
    simpa [N, Matrix.conjTranspose_mul, particle_number_adjoint] using hh.symm
  change N * ((1 / 2 : ℂ) • (H + Hᴴ)) = ((1 / 2 : ℂ) • (H + Hᴴ)) * N
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hraw, hadj]

/-- The norm of every Hermitian grouped electronic matrix is bounded by its coefficient mass. -/
theorem electronic_hamiltonian_norm_le (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ) :
    ‖electronicHamiltonian h g‖ ≤ (∑ p, ‖h p‖) + ∑ p, ‖g p / 2‖ := by
  have hterm {T : Matrix (Reg n) (Reg n) ℂ} (ht : ‖T‖ ≤ 1) (z : ℂ) : ‖z • T‖ ≤ ‖z‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  have hleft : ‖∑ p, h p • oneBodyTerm p‖ ≤ ∑ p, ‖h p‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
      hterm (fermion_product_norm_le_one (creation_norm_le_one _) (annihilation_norm_le_one _)) _)
  have hright : ‖∑ p, (g p / 2) • twoBodyTerm p‖ ≤ ∑ p, ‖g p / 2‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
      hterm (fermion_product_norm_le_one (fermion_product_norm_le_one (fermion_product_norm_le_one
        (creation_norm_le_one _) (creation_norm_le_one _)) (annihilation_norm_le_one _))
        (annihilation_norm_le_one _)) _)
  let H := rawElectronicHamiltonian h g
  have hraw : ‖H‖ ≤ (∑ p, ‖h p‖) + ∑ p, ‖g p / 2‖ :=
    (norm_add_le _ _).trans (add_le_add hleft hright)
  change ‖(1 / 2 : ℂ) • (H + Hᴴ)‖ ≤ _
  rw [norm_smul]
  norm_num at hraw ⊢
  have hadj := norm_add_le H Hᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at hadj
  linarith

/-- Entries connecting distinct particle numbers vanish in the electronic matrix. -/
theorem electronic_off_sector_zero (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ)
    (x y : Reg n) (hne : occupiedModes x ≠ occupiedModes y) :
    electronicHamiltonian h g x y = 0 := by
  have hcomm := electronic_hamiltonian_conserves_number h g
  rw [particle_number_diagonal] at hcomm
  have he := congrArg (fun A : Matrix (Reg n) (Reg n) ℂ => A x y) hcomm
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have hfactor : ((occupiedModes x : ℂ) - (occupiedModes y : ℂ)) * electronicHamiltonian h g x y = 0 := by
    rw [sub_mul, mul_comm (occupiedModes y : ℂ), he, sub_self]
  exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

/-- The coordinate frame for one fixed particle number. -/
def particleFrame (r : ℕ) :
    Matrix (Reg n) {x : Reg n // occupiedModes x = r} ℂ :=
  Matrix.of fun x y => if x = y.val then 1 else 0

/-- The fixed-number coordinate frame is an isometry. -/
theorem particle_frame_isometry (r : ℕ) : IsIsometry (particleFrame (n := n) r) := by
  classical
  change (particleFrame (n := n) r)ᴴ * particleFrame (n := n) r = 1
  ext a b
  by_cases h : a = b
  · subst b
    simp [particleFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  · have hv : a.val ≠ b.val := fun e => h (Subtype.ext e)
    simp [particleFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite, h, Ne.symm hv]

/-- Compression to a particle-number sector retains the coefficient-mass norm bound. -/
theorem electronic_sector_norm_le (r : ℕ) (h : Fin n × Fin n → ℂ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → ℂ) :
    ‖compress (particleFrame r) (electronicHamiltonian h g) (particleFrame r)‖ ≤
      (∑ p, ‖h p‖) + ∑ p, ‖g p / 2‖ :=
  (compress_norm_le (particle_frame_isometry r) (particle_frame_isometry r) _).trans
    (electronic_hamiltonian_norm_le h g)

end Qatlib.Concepts.ChemTrotter.FermionModel
