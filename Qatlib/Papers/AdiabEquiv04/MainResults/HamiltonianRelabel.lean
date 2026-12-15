/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.FiniteSecondPerturbation
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError

@[expose] public section

/-!
# Relabeling the finite basis of a Hamiltonian

The physical clock basis in [AharonovEtAl2007Adiabatic], Theorem 3.15,
is a product of computational and clock configurations. Relabeling
by a finite coordinate type preserves ground vectors and lower
bounds on the gap.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_one_le)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The change-of-coordinate matrix for a bijection of the basis labels. -/
def basisRelabel (e : ι ≃ κ) : Matrix ι κ ℂ :=
  fun i j => if e i = j then 1 else 0

omit [Fintype ι] [Fintype κ] in
/-- The change-of-coordinate matrix has inverse its adjoint. -/
theorem basis_relabel_adjoint (e : ι ≃ κ) :
    (basisRelabel e)ᴴ = basisRelabel e.symm := by
  ext j i
  by_cases h : e i = j
  · have h' : e.symm j = i := by rw [← h, Equiv.symm_apply_apply]
    simp [Matrix.conjTranspose_apply, basisRelabel, h, h']
  · have h' : e.symm j ≠ i := fun hi => h (by rw [← hi, Equiv.apply_symm_apply])
    simp [Matrix.conjTranspose_apply, basisRelabel, h, h']

omit [Fintype κ] [DecidableEq ι] in
/-- Relabeling preserves all inner products. -/
theorem basis_relabel_isometry (e : ι ≃ κ) : (basisRelabel e)ᴴ * basisRelabel e = 1 := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j), Matrix.one_apply]
  · simp [Matrix.conjTranspose_apply, basisRelabel]
  · intro i _ hi
    have hneq : e i ≠ j := fun h => hi (e.injective (h.trans (e.apply_symm_apply j).symm))
    simp [Matrix.conjTranspose_apply, basisRelabel, hneq]
  · simp

omit [Fintype ι] in
/-- The equinumerous relabeling is also a surjective isometry. -/
theorem basis_relabel_surjective (e : ι ≃ κ) : basisRelabel e * (basisRelabel e)ᴴ = 1 := by
  rw [basis_relabel_adjoint]
  have h := basis_relabel_isometry e.symm
  rw [basis_relabel_adjoint, Equiv.symm_symm] at h
  exact h

omit [DecidableEq ι] in
/-- The matrix of a coordinate bijection is contractive in Euclidean operator norm. -/
theorem basis_relabel_norm (e : ι ≃ κ) : ‖basisRelabel e‖ ≤ 1 := by
  have h : ‖basisRelabel e‖ * ‖basisRelabel e‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, basis_relabel_isometry]
    exact l2_norm_one_le
  nlinarith only [h, norm_nonneg (basisRelabel e)]

/-- Present the same Hermitian operator in the relabeled coordinates. -/
def relabelHamiltonian (e : ι ≃ κ) (H : Hamiltonian ι) : Hamiltonian κ :=
  restrict (basisRelabel e) H (basis_relabel_isometry e)

/-- Basis relabeling commutes with the affine interpolation of the endpoints. -/
theorem relabel_hamiltonian_path (e : ι ≃ κ) (A B : Hamiltonian ι) (s : ℝ) :
    relabelHamiltonian e (A.path B s) = (relabelHamiltonian e A).path (relabelHamiltonian e B) s := by
  have he (C D : Hamiltonian κ) (h : C.mat = D.mat) : C = D := by
    cases C
    cases D
    simp_all
  apply he
  let V := basisRelabel e
  change Vᴴ * ((↑(1 - s) : ℂ) • A.mat + (s : ℂ) • B.mat) * V =
    (↑(1 - s) : ℂ) • (Vᴴ * A.mat * V) + (s : ℂ) • (Vᴴ * B.mat * V)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The drive in new coordinates has operator norm at most that of the physical drive. -/
theorem relabel_drive_norm_le (e : ι ≃ κ) (A B : Hamiltonian ι) :
    ‖(relabelHamiltonian e B).mat - (relabelHamiltonian e A).mat‖ ≤ ‖B.mat - A.mat‖ := by
  let V := basisRelabel e
  have he : ‖V‖ ≤ 1 := basis_relabel_norm e
  have hVh : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact he
  change ‖Vᴴ * B.mat * V - Vᴴ * A.mat * V‖ ≤ _
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  calc
    _ ≤ ‖Vᴴ * (B.mat - A.mat)‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Vᴴ * (B.mat - A.mat)‖ := mul_le_of_le_one_right (norm_nonneg _) he
    _ ≤ ‖Vᴴ‖ * ‖B.mat - A.mat‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hVh

/-- Every vector expressed in relabeled coordinates lifts back exactly. -/
theorem basis_relabel_lift (e : ι ≃ κ) (x : Vector ι) :
    basisRelabel e *ᵥ ((basisRelabel e)ᴴ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, basis_relabel_surjective, Matrix.one_mulVec]

/-- A coordinate bijection preserves normalized ground vectors in both directions. -/
theorem relabel_ground_iff (e : ι ≃ κ) (H : Hamiltonian ι) (x : Vector κ) :
    IsGroundVector (relabelHamiltonian e H) x ↔ IsGroundVector H (basisRelabel e *ᵥ x) := by
  let V := basisRelabel e
  have hi : Vᴴ * V = 1 := basis_relabel_isometry e
  have hr (w : Vector κ) : rayleigh (relabelHamiltonian e H).mat w =
      rayleigh H.mat (V *ᵥ w) := rayleigh_isometry V hi H w
  constructor
  · intro hx
    refine ⟨(normSq_isometry V hi _).trans hx.1, fun y hy => ?_⟩
    let w := Vᴴ *ᵥ y
    have hl : V *ᵥ w = y := basis_relabel_lift e y
    have hn : IsNormalized w := by
      have ht := normSq_isometry V hi w
      rw [hl, show normSq y = 1 from hy] at ht
      exact ht.symm
    have hh := hx.2 w hn
    rw [hr, hr, hl] at hh
    exact hh
  · intro hx
    refine ⟨(normSq_isometry V hi _).symm.trans hx.1, fun y hy => ?_⟩
    rw [hr, hr]
    exact hx.2 _ ((normSq_isometry V hi y).trans hy)

/-- Relabeling preserves the lower bound on the gap between the lowest
two energies, counting multiplicity. -/
theorem relabel_gap_at_least (e : ι ≃ κ) (H : Hamiltonian ι) (γ : ℝ)
    (h : GapAtLeast H γ) : GapAtLeast (relabelHamiltonian e H) γ := by
  obtain ⟨hι, hg⟩ := h
  have hκ : 2 ≤ Fintype.card κ := by rw [← Fintype.card_congr e]; exact hι
  let A := relabelHamiltonian e H
  let V := basisRelabel e
  have hi : Vᴴ * V = 1 := basis_relabel_isometry e
  have hr (w : Vector κ) : rayleigh A.mat w = rayleigh H.mat (V *ᵥ w) :=
    rayleigh_isometry V hi H w
  obtain ⟨x, hx⟩ := exists_groundVec A (by omega)
  have hX := (relabel_ground_iff e H x).1 hx
  have hground : groundEnergy A (by omega) = groundEnergy H (by omega) := by
    rw [← rayleigh_of_groundVector A (by omega) x hx, hr,
      rayleigh_of_groundVector H (by omega) _ hX]
  obtain ⟨v, hv, hov, hlow⟩ := exists_low_rayleigh_orth A hκ x
  have hvLift : IsNormalized (V *ᵥ v) := (normSq_isometry V hi v).trans hv
  have hoLift : (star (V *ᵥ x)) ⬝ᵥ (V *ᵥ v) = 0 := by
    rw [← dotProduct_star_mulVec_left V x, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    exact hov
  have hnext := secondLowest_le_rayleigh_of_orth_ground H hι (V *ᵥ x) (V *ᵥ v) hX hvLift hoLift
  rw [← hr] at hnext
  have hc := hnext.trans hlow
  refine ⟨hκ, ?_⟩
  unfold spectralGap at hg ⊢
  rw [hground]
  linarith only [hg, hc]

/-- An isometry which relabels all coordinates intertwines the original
Hamiltonian with its matrix in the new coordinates. -/
theorem relabel_hamiltonian_intertwines (e : ι ≃ κ) (H : Hamiltonian ι) :
    H.mat * basisRelabel e = basisRelabel e * (relabelHamiltonian e H).mat := by
  let V := basisRelabel e
  have hi : V * Vᴴ = 1 := basis_relabel_surjective e
  change H.mat * V = V * (Vᴴ * H.mat * V)
  calc
    _ = (V * Vᴴ) * H.mat * V := by rw [hi, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

end Qatlib.Papers.AdiabEquiv04.MainResults
