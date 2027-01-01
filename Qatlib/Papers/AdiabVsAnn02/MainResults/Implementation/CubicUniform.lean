/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicMean
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second-order control for families of analytic rows

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Uniform positive bound for a continuous function on a compact set. -/
theorem bound_compact {α : Type*} [TopologicalSpace α] {S : Set α} {F : α → ℝ}
    (hc : IsCompact S) (hf : ∀ x ∈ S, ContinuousAt F x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, |F x| ≤ C := by
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuousOn (f := F)
    fun x hx => (hf x hx).continuousWithinAt
  refine ⟨|C|+1,by positivity,fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (h x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

/-- Partial derivative in the mesh variable at fixed parameters. -/
def vertical (F : P × ℝ → ℝ) (p : P × ℝ) := fderiv ℝ F p (0,1)

private theorem analytic_vertical {F : P × ℝ → ℝ} {p : P × ℝ} (hf : AnalyticAt ℝ F p) :
    AnalyticAt ℝ (vertical F) p :=
  ((hf.fderiv.contDiffAt (n := ω)).clm_apply contDiffAt_const).analyticAt

private theorem vertical_deriv {F : P × ℝ → ℝ} {p : P} (hf : AnalyticAt ℝ F (p,x)) :
    HasDerivAt (fun r => F (p,r)) (vertical F (p,x)) x :=
  hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))

omit [NormedSpace ℝ P] in
/-- Uniform tube around a compact family at zero mesh. -/
theorem compact_tube {K : Set P} {U : Set (P × ℝ)} (hk : IsCompact K) (ho : IsOpen U)
    (hf : ∀ p ∈ K, (p,0) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ h ∈ Set.Icc (-δ) δ, (p,h) ∈ U := by
  obtain ⟨_,V,_,hv,hk',he,hu⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := (0:ℝ))) ho (by
      rintro ⟨p,r⟩ ⟨hp,hr⟩
      change r = 0 at hr
      subst r
      exact hf p hp)
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hv.mem_nhds (he (Set.mem_singleton 0)))
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add] at hδ
  exact ⟨δ,hd,fun _ hp _ hh => hu ⟨hk' hp,hδ hh⟩⟩

/-- A compact family of real analytic stencil evaluations has a uniform
quadratic remainder. Only joint analyticity near zero mesh is required. -/
theorem uniform_first {K : Set P} (F : P × ℝ → ℝ) (hk : IsCompact K)
    (hf : ∀ p ∈ K, AnalyticAt ℝ F (p,0)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ K, ∀ h : ℝ, |h| ≤ δ →
      ∀ D : ℝ, HasDerivAt (fun r => F (p,r)) D 0 → |F (p,h)-F (p,0)-h*D| ≤ C*h^2 := by
  obtain ⟨δ,hd,ht⟩ := compact_tube hk (isOpen_analyticAt ℝ F) hf
  obtain ⟨C,hc,hb⟩ := bound_compact (hk.prod (isCompact_Icc (a := -δ) (b := δ)))
    (F := vertical (vertical F)) (fun x hx =>
      (analytic_vertical (analytic_vertical (ht x.1 hx.1 x.2 hx.2))).continuousAt)
  refine ⟨δ,C,hd,hc,?_⟩
  intro p hp h hh D hD
  have h₁ := fun r hr => vertical_deriv (F := F) (ht p hp r hr)
  have h₂ := fun r hr => vertical_deriv (analytic_vertical (F := F) (ht p hp r hr))
  have hz : (0:ℝ) ∈ Set.Icc (-δ) δ := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have he := first_bound Set.ordConnected_Icc hz (abs_le.mp hh) h₁ h₂
    (fun r hr => hb (p,r) ⟨hp,hr⟩)
  rw [sub_zero,sq_abs,← hD.unique (h₁ 0 hz)] at he
  exact he

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
