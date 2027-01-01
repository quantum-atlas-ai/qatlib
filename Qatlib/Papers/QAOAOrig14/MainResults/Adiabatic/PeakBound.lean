/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Peak
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Continuity of the upper edge and stability of measured energy

Use the operator norm of the perturbation. Both estimates are uniform
in the finite dimension and do not divide by a spectral gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

variable {A B : E →L[ℂ] E} {x y : E}

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- A normalized ket reads a change of observable contractively. -/
theorem energy_change (A B : E →L[ℂ] E) (hx : ‖x‖ = 1) :
    |energy A x - energy B x| ≤ ‖A - B‖ := by
  rw [energy,energy,← Complex.sub_re,← inner_sub_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hx,mul_one]
  simpa only [hx,mul_one] using! (A-B).le_opNorm x

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- Stability under a perturbation of the ket at fixed observable. -/
theorem state_change (A : E →L[ℂ] E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |energy A x - energy A y| ≤ 2 * ‖A‖ * ‖x-y‖ := by
  have he : ⟪A x,x⟫_ℂ - ⟪A y,y⟫_ℂ =
      ⟪A (x-y),x⟫_ℂ + ⟪A y,x-y⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [energy,energy,← Complex.sub_re,he]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [two_mul,add_mul]
  apply add_le_add
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,mul_one]
    exact A.le_opNorm _
  · refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (by simpa [hy] using A.le_opNorm y) (norm_nonneg _)

private theorem peak_one_side (A B : E →L[ℂ] E) : peak A - peak B ≤ ‖A-B‖ := by
  obtain ⟨x,hx,h⟩ := peak_witness A
  rw [← h]
  exact (sub_le_sub_left (energy_le B hx) _).trans
    ((le_abs_self _).trans (energy_change A B hx))

/-- A Lipschitz bound for the greatest Rayleigh value. -/
theorem peak_change (A B : E →L[ℂ] E) : |peak A - peak B| ≤ ‖A-B‖ := by
  rw [abs_sub_le_iff]
  exact ⟨peak_one_side A B,(peak_one_side B A).trans_eq (norm_sub_rev _ _)⟩

/-- The upper edge varies continuously, even through degeneracy. -/
theorem peak_continuous : Continuous (peak : (E →L[ℂ] E) → ℝ) := by
  have h : LipschitzWith 1 (peak : (E →L[ℂ] E) → ℝ) :=
    lipschitzWith_iff_dist_le_mul.mpr (fun A B => by
      simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul] using peak_change A B)
  exact h.continuous

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
