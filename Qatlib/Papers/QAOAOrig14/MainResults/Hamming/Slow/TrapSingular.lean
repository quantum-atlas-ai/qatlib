/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two finite operator estimates for the terminal spectral window
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open ContinuousLinearMap
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable {A B X Y : E →L[ℂ] E}


/-- The norm of a nonzero operator on the finite weight space is
realized by a pair of left and right singular vectors. -/
theorem norm_pair [FiniteDimensional ℂ E] (hA : A ≠ 0) :
    ∃ u v : E, v ≠ 0 ∧ A v = (‖A‖:ℂ) • u ∧ star A u = (‖A‖:ℂ) • v := by
  have hg := CStarAlgebra.norm_mem_spectrum_of_nonneg (star A*A) (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self,← spectrum.algebraMap_mem_iff ℂ,
    ContinuousLinearMap.spectrum_eq] at hg
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hg).exists_hasEigenvector
  have he : star A (A v) = ((‖A‖:ℂ)*(‖A‖:ℂ)) • v := by
    rw [← Complex.ofReal_mul]
    exact hv.apply_eq_smul
  have hp : (‖A‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)
  refine ⟨(‖A‖:ℂ)⁻¹ • A v,v,hv.2,?_,?_⟩
  · rw [smul_inv_smul₀ hp]
  · rw [map_smul,he,smul_smul,inv_mul_cancel_left₀ hp]

omit [Nontrivial E] in
/-- For a nonnegative contraction, its squared norm on a vector
is bounded by its quadratic form on that vector. -/
theorem square_contraction (hx : 0 ≤ X) (h : ‖X‖ ≤ 1) (u : E) :
    ‖X u‖^2 ≤ (⟪X u,u⟫_ℂ).re := by
  have ha := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hx h
  have hb := (ContinuousLinearMap.le_def.mp ha).re_inner_nonneg_left u
  have hc := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx).inner_left_eq_inner_right
    (X u) u
  change 0 ≤ (⟪X u-X (X u),u⟫_ℂ).re at hb
  rw [inner_sub_left,hc,inner_self_eq_norm_sq_to_K,Complex.sub_re] at hb
  have hh : ((‖X u‖:ℂ)^2).re ≤ (⟪X u,u⟫_ℂ).re := sub_nonneg.mp hb
  rwa [← Complex.ofReal_pow,Complex.ofReal_re] at hh

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
