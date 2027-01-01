/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Isolating the spectral bottom using the ordered matrix gap

The comparison uses the two last indices in the descending
eigenvalue list. The lower bound for the gap rules out a repeated
lowest eigenvalue.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Matrix Set
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
open Coherent Tunneling

/-- A strictly positive lower bound on the ordered matrix gap
isolates the full complex ground projection with that same bound. -/
theorem isolate (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι) {g : ℝ}
    (hg : 0 < g) (he : g ≤ lowTwoGapD A ha) :
    Isolated (lift A) (groundEnergy (lift A)) g := by
  let i : Fin (Fintype.card ι) := ⟨Fintype.card ι-1,by omega⟩
  have hf : IsLeast (spectrum ℝ (lift A)) (ha.eigenvalues₀ i) := by
    rw [lift_ordered ha]
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact ha.eigenvalues₀_antitone (show j ≤ i by rw [Fin.le_def]; unfold i; dsimp; omega)
  have h : groundEnergy (lift A) = ha.eigenvalues₀ i := hf.csInf_eq
  rw [lowTwoGapD,dite_eq_left hc,lowTwoGap] at he
  refine ⟨lift_self ha,h.symm ▸ hf.1,hg,?_⟩
  intro x hx hn
  rw [h] at hn ⊢
  rw [lift_ordered ha] at hx
  obtain ⟨j,rfl⟩ := hx
  have hne : j ≠ i := fun eq => hn (congrArg ha.eigenvalues₀ eq)
  have hl : j.val ≠ Fintype.card ι-1 := fun e => hne (Fin.ext e)
  have hj : j ≤ (⟨Fintype.card ι-2,by omega⟩ : Fin (Fintype.card ι)) :=
    Fin.mk_le_mk.mpr (by omega)
  exact (he.trans (sub_le_sub_right (ha.eigenvalues₀_antitone hj) _)).trans (le_abs_self _)

/-- A Rayleigh interval on real vectors bounds every spectral value
of the complexified matrix. -/
theorem spectral_box (ha : A.IsHermitian) {a b : ℝ}
    (h : ∀ v : ι → ℝ, (∑ i, v i^2) = 1 → mean v A ∈ Icc a b)
    {x : ℝ} (hx : x ∈ spectrum ℝ (lift A)) : x ∈ Icc a b := by
  rw [lift_spectrum,ha.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j,rfl⟩ := hx
  have hn := eigenvector_norm ha j
  exact (mean_of_eigen (ha.mulVec_eigenvectorBasis j) hn) ▸ h _ hn

/-- A nonnegative Rayleigh interval controls the complex operator
norm by its upper endpoint. -/
theorem norm_bound (ha : A.IsHermitian) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : ι → ℝ, (∑ i, v i^2) = 1 → mean v A ∈ Icc (0:ℝ) b) :
    ‖lift A‖ ≤ b := by
  rw [← cfc_id ℝ (lift A) (lift_self ha)]
  apply norm_cfc_le hb
  intro x hx
  have he := spectral_box ha h hx
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg he.1] using he.2

/-- A nonzero real null vector of a positive matrix is a witness
that its actual ground energy in the complex space is zero. -/
theorem energy_zero (ha : A.IsHermitian) {b : ℝ}
    (h : ∀ v : ι → ℝ, (∑ i, v i^2) = 1 → mean v A ∈ Icc (0:ℝ) b)
    {v : ι → ℝ} (hv : v ≠ 0) (he : A *ᵥ v = 0) :
    groundEnergy (lift A) = 0 := by
  have hx : 0 ∈ spectrum ℝ (lift A) := by
    rw [lift_spectrum,spectrum.mem_iff,map_zero,zero_sub]
    intro hneg
    have hu : IsUnit A := by simpa using hneg.neg
    exact hv (mulVec_injective_iff_isUnit.mpr hu (he.trans (mulVec_zero _).symm))
  exact (show IsLeast (spectrum ℝ (lift A)) 0 from
    ⟨hx,fun _ hy => (spectral_box ha h hy).1⟩).csInf_eq

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
