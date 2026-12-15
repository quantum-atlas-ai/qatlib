/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.FermionAlgebra.CarJordanWigner.Fermion
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Ordered fermionic pair density under complex orbital rotations

An ordered pair `(p,q)` annihilates as `a_q a_p`. The density indexed first by
creation labels and then by annihilation labels uses the corresponding product
of occupation-basis Jordan--Wigner matrices. A physical orbital lift of a
one-body matrix induces a conjugate-transpose transformation on these
ordered pair indices.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix
open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner

namespace Qatlib.Concepts.FermionAlgebra.CarJordanWigner

variable {n : ℕ}

/-- The annihilation word for the ordered pair `(p,q)`. -/
def pairAnnihilation (pq : Fin n × Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  annihilation pq.2 * annihilation pq.1

/-- The diagonal occupation projector for a mode, in the actual register basis. -/
private theorem number_op_diagonal (i : Fin n) :
    numberOp i = Matrix.diagonal (fun x : Reg n ↦ if x i then (1 : ℂ) else 0) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [num_apply]
  · simp [num_apply, h, Ne.symm h]

/-- The CAR imply that a distinct pair is measured by the corresponding two-number projector. -/
theorem pair_occupation_effect (p q : Fin n) (hpq : p ≠ q) :
    (pairAnnihilation (p,q))ᴴ * pairAnnihilation (p,q) =
      Matrix.diagonal (fun x : Reg n ↦ if x p ∧ x q then (1 : ℂ) else 0) := by
  have hcar : annihilation q * creation p = -(creation p * annihilation q) :=
    eq_neg_of_add_eq_zero_left (by simpa [Ne.symm hpq] using ((g1 n).1 q p).1)
  have hcre : creation q * creation p = -(creation p * creation q) :=
    eq_neg_of_add_eq_zero_left ((g1 n).1 q p).2.2
  have hcomm : numberOp q * creation p = creation p * numberOp q := by
    rw [numberOp_eq q]
    calc
      _ = creation q * (annihilation q * creation p) := Matrix.mul_assoc ..
      _ = -((creation q * creation p) * annihilation q) := by
        rw [hcar, mul_neg, Matrix.mul_assoc]
      _ = _ := by rw [hcre, neg_mul, neg_neg, Matrix.mul_assoc]
  have hpair : (pairAnnihilation (p,q))ᴴ * pairAnnihilation (p,q) = numberOp q * numberOp p := by
    simp only [pairAnnihilation, Matrix.conjTranspose_mul, ← creation_eq_conjTranspose]
    calc
      _ = creation p * ((creation q * annihilation q) * annihilation p) := by
        simp only [Matrix.mul_assoc]
      _ = creation p * (numberOp q * annihilation p) := by rw [numberOp_eq q]
      _ = numberOp q * (creation p * annihilation p) := by
        rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
      _ = _ := by rw [numberOp_eq p]
  rw [hpair, number_op_diagonal q, number_op_diagonal p, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  cases h₁ : x p <;> cases h₂ : x q <;> simp [*]

/-- The two-particle density in creation-first order, without changing its trace convention. -/
def pairDensity (ρ : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun pq rs ↦ Matrix.trace ((pairAnnihilation pq)ᴴ * pairAnnihilation rs * ρ)

/-- The ordered-pair product of one-body orbital matrix entries. -/
def orderedPairRotation (u : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun pq rs ↦ u pq.1 rs.1 * u pq.2 rs.2

/-- The source tensor product has exactly the ordered pair indices used by the density. -/
theorem ordered_pair_rotation_eq_kronecker (u : Matrix (Fin n) (Fin n) ℂ) :
    orderedPairRotation u = u ⊗ₖ u := rfl

/-- The source's one-body action on creation operators, in its row-index convention. -/
def ActsOnCreation (U : Matrix (Reg n) (Reg n) ℂ) (u : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ p, Uᴴ * creation p * U = ∑ j, (u p j) • creation j

/-- The source's creation-first entry agrees with the underlying four-operator trace. -/
theorem pair_density_entry (ρ : Matrix (Reg n) (Reg n) ℂ) (p q r s : Fin n) :
    pairDensity ρ (p,q) (r,s) =
      Matrix.trace (creation p * creation q * annihilation s * annihilation r * ρ) := by
  simp only [pairDensity, pairAnnihilation, Matrix.conjTranspose_mul,
    ← creation_eq_conjTranspose, Matrix.mul_assoc]

/-- The two-particle density of a Hermitian input is Hermitian. -/
theorem pair_density_adjoint {ρ : Matrix (Reg n) (Reg n) ℂ} (hρ : ρᴴ = ρ) :
    (pairDensity ρ)ᴴ = pairDensity ρ := by
  ext pq rs
  rw [Matrix.conjTranspose_apply]
  change star (Matrix.trace ((pairAnnihilation rs)ᴴ * pairAnnihilation pq * ρ)) =
    Matrix.trace ((pairAnnihilation pq)ᴴ * pairAnnihilation rs * ρ)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ, Matrix.trace_mul_comm]

/-- A unitary Heisenberg pullback preserves products. -/
private theorem pullback_mul (U : Matrix (Reg n) (Reg n) ℂ)
    (hU : U * Uᴴ = 1) (A B : Matrix (Reg n) (Reg n) ℂ) :
    (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
  calc
    _ = Uᴴ * (A * ((U * Uᴴ) * B)) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, one_mul]

/-- Adjointing the creator action conjugates the orbital coefficients. -/
private theorem pullback_annihilation {U : Matrix (Reg n) (Reg n) ℂ}
    {u : Matrix (Fin n) (Fin n) ℂ} (h : ActsOnCreation U u) (p : Fin n) :
    Uᴴ * annihilation p * U = ∑ i, (star (u p i)) • annihilation i := by
  have hp := congrArg Matrix.conjTranspose (h p)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, creation_eq_conjTranspose,
    Matrix.mul_assoc] using hp

/-- Multiplying the two annihilation actions gives the ordered pair coefficients. -/
private theorem pullback_pair {U : Matrix (Reg n) (Reg n) ℂ}
    {u : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u)
    (pq : Fin n × Fin n) :
    Uᴴ * pairAnnihilation pq * U =
      ∑ ij, (star (orderedPairRotation u pq ij)) • pairAnnihilation ij := by
  rw [pairAnnihilation, ← pullback_mul U hU,
    pullback_annihilation hu pq.2, pullback_annihilation hu pq.1, Fintype.sum_mul_sum]
  simp only [Fintype.sum_prod_type, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    orderedPairRotation, star_mul, pairAnnihilation]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm (star (u pq.1 i))]

/-- An orbital lift transforms the physical two-particle density by the ordered-pair
matrix and its adjoint. The pair transformation follows from the one-body action. -/
theorem pair_density_rotate (ρ U : Matrix (Reg n) (Reg n) ℂ)
    (u : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hu : ActsOnCreation U u) :
    pairDensity (U * ρ * Uᴴ) =
      orderedPairRotation u * pairDensity ρ * (orderedPairRotation u)ᴴ := by
  ext pq rs
  let A := pairAnnihilation pq
  let B := pairAnnihilation rs
  let K := orderedPairRotation u
  have ha : Uᴴ * Aᴴ * U = ∑ ij, (K pq ij) • (pairAnnihilation ij)ᴴ := by
    have h := congrArg Matrix.conjTranspose (pullback_pair hU hu pq)
    simpa only [A, K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.mul_assoc, star_star] using h
  have hb : Uᴴ * B * U = ∑ kl, (star (K rs kl)) • pairAnnihilation kl :=
    pullback_pair hU hu rs
  change Matrix.trace (Aᴴ * B * (U * ρ * Uᴴ)) = (K * pairDensity ρ * Kᴴ) pq rs
  calc
    Matrix.trace (Aᴴ * B * (U * ρ * Uᴴ)) =
        Matrix.trace ((Uᴴ * Aᴴ * U) * (Uᴴ * B * U) * ρ) := by
      rw [pullback_mul U hU]
      rw [show Aᴴ * B * (U * ρ * Uᴴ) = (Aᴴ * B * U * ρ) * Uᴴ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = (K * pairDensity ρ * Kᴴ) pq rs := by
      rw [ha, hb, Fintype.sum_mul_sum]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairDensity, Finset.sum_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun kl _ ↦ Finset.sum_congr rfl fun ij _ ↦ by ring

/-- The Fock-space operator that applies a phase to one occupied mode. The conjugate in
the entry makes the given phase the coefficient of the Heisenberg creation map. -/
def occupationPhase (i : Fin n) (z : ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal (fun x : Reg n ↦ if x i then star z else 1)

/-- The same mode phase written in the one-body basis. -/
def orbitalPhase (i : Fin n) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun j ↦ if j = i then z else 1)

/-- A unit-modulus occupied-mode phase is a unitary matrix on the actual Fock basis. -/
theorem occupation_phase_unitary (i : Fin n) (z : ℂ) (hz : star z * z = 1) :
    occupationPhase i z * (occupationPhase i z)ᴴ = 1 := by
  rw [occupationPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ←
    Matrix.diagonal_one]
  congr 1
  funext x
  by_cases hx : x i = true
  · simpa only [Pi.star_apply, hx, ite_true, star_star] using hz
  · simp [Pi.star_apply, hx]

/-- The actual Fock-space phase implements the diagonal one-body creator transformation. -/
theorem occupation_phase_creation (i : Fin n) (z : ℂ) (hz : star z * z = 1) :
    ActsOnCreation (occupationPhase i z) (orbitalPhase i z) := by
  intro p
  have hs : (∑ j, orbitalPhase i z p j • creation j) =
      (if p = i then z else 1) • creation p := by
    rw [Finset.sum_eq_single p]
    · simp [orbitalPhase]
    · intro j _ hp
      simp [orbitalPhase, Ne.symm hp]
    · simp
  rw [hs]
  ext y x
  rw [occupationPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply]
  simp only [Pi.star_apply, cre_apply, smul_eq_mul]
  by_cases hc : ¬ x p ∧ y = Function.update x p true
  · rw [ite_eq_left hc]
    obtain ⟨hx, hy⟩ := hc
    by_cases hp : p = i
    · subst p
      have hyi : y i = true := by rw [hy, Function.update_self]
      simp [hyi, hx]
    · have hyi : y i = x i := by rw [hy, Function.update_of_ne (Ne.symm hp)]
      rw [ite_eq_right hp, one_mul, hyi]
      by_cases ho : x i = true
      · rw [ite_eq_left ho, star_star]
        calc
          _ = (star z * z) * jwSign p y := by ring
          _ = _ := by rw [hz, one_mul]
      · simp [ho]
  · simp only [hc, ite_false, mul_zero, zero_mul]

/-- In a diagonal orbital change, the ordered pair receives the product of its phases. -/
theorem ordered_pair_diagonal (f : Fin n → ℂ) :
    orderedPairRotation (Matrix.diagonal f) =
      Matrix.diagonal (fun pq : Fin n × Fin n ↦ f pq.1 * f pq.2) := by
  ext ⟨p,q⟩ ⟨r,s⟩
  by_cases hp : p = r <;> by_cases hq : q = s <;>
    simp [orderedPairRotation, Prod.ext_iff, hp, hq]

/-- A complex pair phase multiplies the right index by the conjugate of its phase. -/
theorem pair_density_phase_entry (ρ : Matrix (Reg n) (Reg n) ℂ)
    (i : Fin n) (z : ℂ) (hz : star z * z = 1) (pq rs : Fin n × Fin n) :
    let d : Fin n → ℂ := fun j ↦ if j = i then z else 1
    let U := occupationPhase i z
    pairDensity (U * ρ * Uᴴ) pq rs =
      (d pq.1 * d pq.2) * pairDensity ρ pq rs * star (d rs.1 * d rs.2) := by
  dsimp only
  rw [pair_density_rotate ρ _ _ (occupation_phase_unitary i z hz)
    (occupation_phase_creation i z hz), orbitalPhase, ordered_pair_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]

end Qatlib.Concepts.FermionAlgebra.CarJordanWigner
