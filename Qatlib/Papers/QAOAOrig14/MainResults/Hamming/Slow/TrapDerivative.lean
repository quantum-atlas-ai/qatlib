/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCoupling
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Retaining the off-diagonal coupling in the correction derivative
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable (D : Data E) {s : ℝ}


omit [Nontrivial E] [CompleteSpace E] in
private theorem product {A B : E →L[ℂ] E} {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- The shifted slope costs at most twice the physical velocity. -/
theorem shift_speed (hs : s ∈ Ioo (0:ℝ) 1) : ‖deriv D.Z s‖ ≤ 2*‖D.B‖ := by
  rw [(shift_derivative D hs).deriv]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl (level_slope D hs)

/-- The actual derivative of the off-diagonal block retains one
power of the block norm. -/
theorem coupling_speed (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖deriv (coupling D) s‖ ≤ 8*D.g⁻¹*‖D.B‖*‖coupling D s‖ := by
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hp := projection_speed D hs
  have hp' := hp.trans (mul_le_mul_of_nonneg_left (coupling_bound D ht) (by norm_num))
  have hr : ‖D.R s‖ ≤ D.g⁻¹ := (D.isolated _ ht).reduced_le
  have hu : ‖D.P s‖ ≤ 1 := (D.isolated _ ht).proj_norm.le
  have he : ‖-deriv D.P s-D.R s*deriv D.Z s‖ ≤ 4*D.g⁻¹*‖D.B‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    exact (add_le_add hp' (product hr (shift_speed D hs))).trans_eq (by ring)
  have hv : ‖D.B‖ ≤ ‖D.B‖ := le_rfl
  rw [(coupling_derivative D hs).deriv]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (product he le_rfl) (product (product (product hr hp) hv) hu)))
    (product (product hr hv) hp)).trans_eq ?_
  ring

private theorem inverse_speed (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖deriv D.R s‖ ≤ 10*D.g⁻¹^2*‖D.B‖ := by
  have hg := D.positive
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  exact D.inverse_change ht ⟨hs.1.le,hs.2.le⟩

/-- A curvature-sensitive estimate for the derivative of the
first correction. Its prefactor is dimension independent. -/
theorem correction_speed (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖deriv D.X s‖ ≤ 36*D.g⁻¹^2*‖D.B‖*‖coupling D s‖ := by
  let Y (t : ℝ) := D.R t*coupling D t
  have he : D.X = fun t => Y t-star (Y t) := by
    funext t
    rw [Data.X,show Y t = D.R t*coupling D t from rfl,star_mul,coupling_star,
      show star (D.R t) = D.R t from (show IsSelfAdjoint (D.R t) from IsSelfAdjoint.cfc)]
    simp only [coupling,mul_assoc]
  have hr : ‖D.R s‖ ≤ D.g⁻¹ := (D.isolated s ⟨hs.1.le,hs.2.le⟩).reduced_le
  have hd := (D.differentiable_R hs).hasDerivAt.fun_mul
    (coupling_derivative D hs).differentiableAt.hasDerivAt
  have hu : ‖deriv Y s‖ ≤ 18*D.g⁻¹^2*‖D.B‖*‖coupling D s‖ := by
    unfold Y
    rw [hd.deriv]
    refine ((norm_add_le _ _).trans (add_le_add (product (inverse_speed D hs) le_rfl)
      (product hr (coupling_speed D hs)))).trans_eq ?_
    ring
  have hy : DifferentiableAt ℝ Y s := hd.differentiableAt
  rw [he]
  change ‖deriv (Y-fun t => star (Y t)) s‖ ≤ _
  rw [(hy.hasDerivAt.sub hy.hasDerivAt.star).deriv]
  apply (norm_sub_le _ _).trans
  rw [norm_star]
  linarith only [hu]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
