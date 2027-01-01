/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.PeakBound
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Top eigenspace and real spectrum in finite dimension

The adiabatic argument uses a simple largest eigenvalue on each
closed interval ending strictly before the final time. At the final
time the optimal eigenspace itself may have arbitrary dimension.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

open Module

variable [CompleteSpace E] {A : E →L[ℂ] E} {x y : E} {r s : ℝ}

omit [CompleteSpace E] [FiniteDimensional ℂ E] [Nontrivial E] in
/-- Normalizing a nonzero eigenvector preserves the eigenvalue. -/
theorem scale_eigen (h : A x = (r:ℂ) • x) (hx : x ≠ 0) :
    let z := ((‖x‖:ℂ)⁻¹) • x
    ‖z‖ = 1 ∧ A z = (r:ℂ) • z := by
  refine ⟨?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rw [map_smul,h,smul_comm]

omit [Nontrivial E] in
/-- Every point in the real spectrum has a unit eigenket. -/
theorem spectrum_unit (hr : r ∈ spectrum ℝ A) :
    ∃ x, ‖x‖ = 1 ∧ A x = (r:ℂ) • x := by
  rw [← spectrum.algebraMap_mem_iff ℂ,ContinuousLinearMap.spectrum_eq,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hr
  obtain ⟨x,hx⟩ := hr.exists_hasEigenvector
  exact ⟨_,scale_eigen (A := A) (r := r) (Module.End.mem_eigenspace_iff.mp hx.1) hx.2⟩

/-- The variational maximum is the actual upper edge of the spectrum. -/
theorem peak_top (ha : IsSelfAdjoint A) : IsGreatest (spectrum ℝ A) (peak A) := by
  constructor
  · obtain ⟨x,hx,he⟩ := peak_witness A
    rw [← spectrum.algebraMap_mem_iff ℂ,ContinuousLinearMap.spectrum_eq,
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    have hw : Module.End.HasEigenvector (A : E →ₗ[ℂ] E) (peak A:ℂ) x :=
      ⟨Module.End.mem_eigenspace_iff.mpr (peak_eigen ha hx he),
        norm_ne_zero_iff.mp (by rw [hx];exact one_ne_zero)⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector hw
  · intro r hr
    obtain ⟨x,hx,h⟩ := spectrum_unit hr
    exact (energy_eq hx h).symm.trans_le (energy_le A hx)

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- Distinct real eigenvalues of a self-adjoint operator have
orthogonal eigenkets. -/
theorem orthogonal_of_ne (ha : IsSelfAdjoint A) (hx : A x = (r:ℂ) • x)
    (hy : A y = (s:ℂ) • y) (hne : r ≠ s) : ⟪x,y⟫_ℂ = 0 := by
  have he : ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := ha.isSymmetric x y
  rw [hx,hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast hne)

/-- Simplicity phrased as absence of a pair of orthogonal maximizers. -/
def SimpleTop (A : E →L[ℂ] E) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → energy A x = peak A →
    energy A y = peak A → ⟪x,y⟫_ℂ ≠ 0

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
