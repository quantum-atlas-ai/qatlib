/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.FermionAlgebra.CarJordanWigner.Fermion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The staggered Jordan–Wigner representation of conformal lattice fermions

In arXiv:2109.14214v1, page 5 interleaves the first component with the adjoint
of the second. Its spin word has a Pauli X prefix and the local factor
`(Z + iY)/2`. A register Hadamard takes the occupation-basis creation
operator to this spin word. The existing finite occupation-basis CAR then
transfer to the actual interleaved fields.
-/

public section

open scoped Matrix BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner

namespace Qatlib.Papers.ConfFieldSim21

noncomputable section

private def tensorWord {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun y x => ∏ j, A j (y j) (x j)

private theorem tensorWord_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorWord A * tensorWord B = tensorWord (fun j => A j * B j) := by
  ext y x
  simp only [tensorWord, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem tensorWord_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorWord A)ᴴ = tensorWord (fun j => (A j)ᴴ) := by
  ext x y
  simp only [tensorWord, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_prod]

private def boolPauli (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y => A (boolEquivFin2 x) (boolEquivFin2 y)

private def sourceLocal : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (boolPauli pauliZ + Complex.I • boolPauli pauliY)

private theorem hadamard_prefix :
    Hadamard * boolPauli pauliZ * Hadamardᴴ = boolPauli pauliX := by
  have hh : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, sqrt2_sq]
  rw [hadamard_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Hadamard, boolPauli,
      boolEquivFin2, pauliX, pauliZ] <;> ring_nf <;> norm_num [hh]

private theorem hadamard_endpoint :
    Hadamard * (boolPauli sigmaMinus)ᴴ * Hadamardᴴ = sourceLocal := by
  have hh : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, sqrt2_sq]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [hadamard_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Hadamard, boolPauli, boolEquivFin2,
      sigmaMinus, pauliX, pauliY, pauliZ, sourceLocal, Matrix.conjTranspose_apply,
      RCLike.star_def, Complex.I_mul_I] <;> ring_nf <;> norm_num [hh, htwo, Complex.I_mul_I]

/-- The spin Jordan–Wigner word in the paper, with X on the prefix and
`(Z + iY)/2` at the selected qubit. -/
def spinFermion {n : ℕ} (i : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  tensorWord fun j => if j < i then boolPauli pauliX else if i < j then 1 else sourceLocal

private def occupationFactor {n : ℕ} (i j : Fin n) : Matrix Bool Bool ℂ :=
  if j < i then boolPauli pauliZ else if i < j then 1 else boolPauli sigmaMinus

private theorem occupation_word {n : ℕ} (i : Fin n) :
    jwPauliWord i = tensorWord (occupationFactor i) := by
  ext x y
  simp only [jwPauliWord, tensorWord, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : j < i
  · cases x j <;> cases y j <;>
      simp [occupationFactor, hij, boolPauli, boolEquivFin2, pauliZ]
  · by_cases hji : i < j
    · simp [occupationFactor, hij, hji, Matrix.one_apply]
    · simp [occupationFactor, hij, hji, boolPauli]

/-- The source spin word is the register Hadamard conjugate of the creation
matrix in Qatlib's convention for occupation-basis indices. -/
theorem spinFermion_eq_hadamard_creation {n : ℕ} (i : Fin n) :
    spinFermion i = HadamardN n * creation i * (HadamardN n)ᴴ := by
  rw [((g1 n).2.2.2.2.1 i).2, occupation_word]
  change spinFermion i =
    tensorWord (fun _ => Hadamard) * (tensorWord (occupationFactor i))ᴴ *
      (tensorWord (fun _ => Hadamard))ᴴ
  rw [tensorWord_conjTranspose, tensorWord_conjTranspose, tensorWord_mul, tensorWord_mul]
  unfold spinFermion
  apply congrArg tensorWord
  funext j
  unfold occupationFactor
  split_ifs
  · have hz : (boolPauli pauliZ)ᴴ = boolPauli pauliZ := by
      ext a b
      cases a <;> cases b <;>
        norm_num [Matrix.conjTranspose_apply, boolPauli, boolEquivFin2, pauliZ, RCLike.star_def]
    rw [hz, hadamard_prefix]
  · rw [Matrix.conjTranspose_one, mul_one, hadamard_conjTranspose, hadamard_mul_self]
  · exact hadamard_endpoint.symm

/-- The two components of each site occupy consecutive qubits in the source register. -/
@[expose] def staggeredMode {n : ℕ} (x : Fin n) (species : Bool) : Fin (2 * n) :=
  ⟨2 * x.val + (if species then 1 else 0), by
    have hx := x.isLt
    cases species
    · change 2 * x.val + 0 < 2 * n
      omega
    · change 2 * x.val + 1 < 2 * n
      omega⟩

private theorem staggeredMode_injective {n : ℕ} (i j : Fin n × Bool) :
    staggeredMode i.1 i.2 = staggeredMode j.1 j.2 ↔ i = j := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  rcases i with ⟨x, s⟩
  rcases j with ⟨y, t⟩
  intro h
  have hv := congrArg Fin.val h
  change 2 * x.val + (if s then 1 else 0) = 2 * y.val + (if t then 1 else 0) at hv
  cases s <;> cases t <;> simp at hv
  · exact Prod.ext (Fin.ext (by omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

/-- Component one is the spin word and component two is the adjoint word,
at their respective interleaved positions. -/
def staggeredField {n : ℕ} (i : Fin n × Bool) : Matrix (Reg (2 * n)) (Reg (2 * n)) ℂ :=
  if i.2 then (spinFermion (staggeredMode i.1 i.2))ᴴ else spinFermion (staggeredMode i.1 i.2)

private def rotate (n : ℕ) : Matrix (Reg n) (Reg n) ℂ ≃⋆ₐ[ℂ] Matrix (Reg n) (Reg n) ℂ :=
  Unitary.conjStarAlgAut ℂ _ ⟨HadamardN n, hadamardN_unitary n⟩

private def occupationField {n : ℕ} (i : Fin n × Bool) : Matrix (Reg (2 * n)) (Reg (2 * n)) ℂ :=
  if i.2 then annihilation (staggeredMode i.1 i.2) else creation (staggeredMode i.1 i.2)

private theorem rotated_field {n : ℕ} (i : Fin n × Bool) :
    staggeredField i = rotate (2 * n) (occupationField i) := by
  have hWord (j : Fin (2 * n)) : spinFermion j = rotate (2 * n) (creation j) :=
    spinFermion_eq_hadamard_creation j
  unfold staggeredField occupationField
  split_ifs
  · rw [hWord]
    change star (rotate (2 * n) (creation _)) = _
    rw [← map_star]
    congr 1
    rw [creation_eq_conjTranspose]
    exact Matrix.conjTranspose_conjTranspose _
  · exact hWord _

private theorem occupation_mixed {n : ℕ} (i j : Fin n × Bool) :
    occupationField i * (occupationField j)ᴴ + (occupationField j)ᴴ * occupationField i =
      (if i = j then 1 else 0) ∧
    occupationField i * occupationField j + occupationField j * occupationField i = 0 := by
  rcases i with ⟨x, s⟩
  rcases j with ⟨y, t⟩
  let a := staggeredMode x s
  let b := staggeredMode y t
  have hCAR := (g1 (2 * n)).1 a b
  have hCAR' := (g1 (2 * n)).1 b a
  have hAdj (j : Fin (2 * n)) : (annihilation j)ᴴ = creation j :=
    (creation_eq_conjTranspose j).symm
  have hAdj' (j : Fin (2 * n)) : (creation j)ᴴ = annihilation j := by
    rw [creation_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hab : a = b ↔ (x, s) = (y, t) := staggeredMode_injective (x, s) (y, t)
  have hba : b = a ↔ (x, s) = (y, t) := eq_comm.trans hab
  cases s <;> cases t
  · exact ⟨by simpa [occupationField, a, b, hAdj', hba, add_comm] using hCAR'.1,
      hCAR.2.2⟩
  · exact ⟨by simpa [occupationField, a, b, hAdj] using hCAR.2.2,
      by simpa [occupationField, a, b, hba, add_comm] using hCAR'.1⟩
  · exact ⟨by simpa [occupationField, a, b, hAdj'] using hCAR.2.1,
      by simpa [occupationField, a, b, hab] using hCAR.1⟩
  · exact ⟨by simpa [occupationField, a, b, hAdj, hab] using hCAR.1, hCAR.2.1⟩

/-- The paper's interleaved Pauli words satisfy the finite canonical anticommutation
relations, with Kronecker delta in both the lattice site and the component. -/
theorem staggeredField_car {n : ℕ} (i j : Fin n × Bool) :
    staggeredField i * (staggeredField j)ᴴ + (staggeredField j)ᴴ * staggeredField i =
      (if i = j then 1 else 0) ∧
    staggeredField i * staggeredField j + staggeredField j * staggeredField i = 0 := by
  rw [rotated_field i, rotated_field j]
  let R := rotate (2 * n)
  change R (occupationField i) * star (R (occupationField j)) +
      star (R (occupationField j)) * R (occupationField i) = _ ∧ _
  obtain ⟨hMixed, hSame⟩ := occupation_mixed i j
  constructor
  · rw [← map_star, ← map_mul, ← map_mul, ← map_add]
    change R (occupationField i * (occupationField j)ᴴ +
      (occupationField j)ᴴ * occupationField i) = _
    rw [hMixed]
    split_ifs <;> simp
  · rw [← map_mul, ← map_mul, ← map_add, hSame, map_zero]

end

end Qatlib.Papers.ConfFieldSim21
