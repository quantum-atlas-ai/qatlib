/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.GroundEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# A two-level Hamiltonian with a prescribed small spectral gap

This example tests the distinction between a pointwise eigenvalue and
a branch in [ElgartHagedorn2012SwitchAdiab, Assumption I.1]. Both levels
are genuine isolated energies. The Hamiltonian has norm one for each
positive gap at most one.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.TwoLevel

open Spectral InnerProductSpace

/-- The two-dimensional complex Hilbert space for the selection example. -/
abbrev Space := EuclideanSpace ℂ (Fin 2)

/-- The first unit vector, which will be the initial ground state. -/
def input : Space := EuclideanSpace.single 0 1

/-- Orthogonal projection onto the first coordinate. -/
def first : Space →L[ℂ] Space := rankOne ℂ input input

/-- The Hamiltonian with energy 1 − g on the first coordinate and 1 on the second. -/
def operator (g : ℝ) : Space →L[ℂ] Space := 1 - g • first

/-- The first coordinate is a normalized vector fixed by the rank-one projection. -/
theorem input_data : ‖input‖ = 1 ∧ first input = input := by
  have hn : ‖input‖ = 1 := EuclideanSpace.orthonormal_single.1 (0 : Fin 2)
  refine ⟨hn, ?_⟩
  rw [first, rankOne_apply, inner_self_eq_norm_sq_to_K, hn]
  simp

/-- The coordinate projection is orthogonal in the complex Hilbert norm. -/
theorem first_projection : IsStarProjection first := isStarProjection_rankOne_self input_data.1

private theorem shifted_hermitian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : E →L[ℂ] E) (hp : IsSelfAdjoint P) (g : ℝ) :
    IsSelfAdjoint (1 - g • P) := by
  change star (1 - g • P) = _
  rw [star_sub, star_one, star_smul, star_trivial, hp.star_eq]

/-- The two-level Hamiltonian is self-adjoint at every real parameter. -/
theorem hermitian (g : ℝ) : IsSelfAdjoint (operator g) :=
  shifted_hermitian first first_projection.isSelfAdjoint g

/-- The input is an eigenvector for the level 1 − g. -/
theorem input_energy (g : ℝ) : operator g input = (1 - g) • input := by
  rw [operator, sub_apply, one_apply_eq_self, smul_apply, input_data.2, sub_smul, one_smul]

private theorem second :
    ∃ y : Space, ‖y‖ = 1 ∧ first y = 0 := by
  refine ⟨EuclideanSpace.single 1 1, EuclideanSpace.orthonormal_single.1 (1 : Fin 2), ?_⟩
  rw [first, rankOne_apply, input, EuclideanSpace.inner_single_left]
  simp

private theorem eigen_mem {A : Space →L[ℂ] Space} {x : Space} (hx : ‖x‖ = 1)
    {e : ℝ} (he : A x = e • x) : e ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  have hz : (e • (1 : Space →L[ℂ] Space) - A) x = 0 := by
    rw [sub_apply, smul_apply, one_apply_eq_self, he, sub_self]
  have hh := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) x
  rw [mul_apply_eq_comp, hz, map_zero, one_apply_eq_self] at hh
  rw [← hh, norm_zero] at hx
  exact zero_ne_one hx

/-- The real spectrum is exactly the two displayed levels. -/
theorem spectrum_pair (g : ℝ) : spectrum ℝ (operator g) = {1 - g, 1} := by
  obtain ⟨y, hy, h₀⟩ := second
  have hy' : operator g y = (1 : ℝ) • y := by
    rw [operator, sub_apply, smul_apply, h₀, smul_zero, sub_zero, one_apply_eq_self, one_smul]
  apply Set.Subset.antisymm
  · have he : cfc (fun x : ℝ => 1 - g • x) first = operator g := by
      have h := first_projection.isSelfAdjoint
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => g • x) first,
        cfc_const_one ℝ first h, cfc_smul g (fun x : ℝ => x), cfc_id' ℝ first h]
      rfl
    rw [← he, cfc_map_spectrum _ _ first_projection.isSelfAdjoint]
    rintro _ ⟨t, ht, rfl⟩
    have hm := first_projection.isIdempotentElem.spectrum_subset ℝ ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> simp
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact eigen_mem input_data.1 (input_energy g)
  exact eigen_mem hy hy'

/-- For positive gaps at most one the constant initial and final operator has norm one. -/
theorem norm_one_operator {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) : ‖operator g‖ = 1 := by
  apply le_antisymm
  · have he : operator g = (1 - g) • (1 : Space →L[ℂ] Space) + g • (1 - first) := by
      rw [operator, sub_smul (1 : ℝ) g (1 : Space →L[ℂ] Space), one_smul, smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hg'),
      Real.norm_eq_abs, abs_of_pos hg, norm_one]
    nlinarith [first_projection.one_sub.norm_le]
  obtain ⟨y, hy, h₀⟩ := second
  have ht := (operator g).le_opNorm y
  rw [hy, mul_one] at ht
  have he : operator g y = y := by
    rw [operator, sub_apply, smul_apply, h₀, smul_zero, sub_zero, one_apply_eq_self]
  rwa [he, hy] at ht

/-- The two levels both satisfy spectral isolation at gap g. The lower one
is the actual bottom of the spectrum. -/
theorem isolated_pair {g : ℝ} (hg : 0 < g) :
    Isolated (operator g) (1 - g) g ∧ Isolated (operator g) 1 g ∧
    groundEnergy (operator g) = 1 - g := by
  have hm : IsLeast (spectrum ℝ (operator g)) (1 - g) := by
    rw [spectrum_pair]
    exact ⟨by simp, by simp [hg.le]⟩
  refine ⟨⟨hermitian g, hm.1, hg, ?_⟩, ⟨hermitian g, by simp [spectrum_pair], hg, ?_⟩,
    (ground_isLeast (hermitian g)).unique hm⟩
  · intro x hx hn
    simp only [spectrum_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [hx.resolve_left hn, sub_sub_cancel, abs_of_pos hg]
  intro x hx hn
  simp only [spectrum_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rw [hx.resolve_right hn, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hg]

end Qatlib.Papers.SwitchAdiab12.MainResults.TwoLevel
