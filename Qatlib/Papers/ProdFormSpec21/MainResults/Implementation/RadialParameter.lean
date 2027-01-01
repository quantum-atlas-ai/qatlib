/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiation on a compact parameter interval

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}
variable {L₁ N₁ : ℝ → ℝ → Matrix (Fin D) (Fin D) ℂ}

/-- Joint continuity on a rectangle gives continuity along every vertical section. -/
theorem section_on {J : Set ℝ}
    (hf : ∀ x ∈ J, ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt (Function.uncurry L₁) (x,t))
    {x : ℝ} (hx : x ∈ J) : ContinuousOn (L₁ x) (Icc 0 1) := by
  intro t ht
  have hh : ContinuousAt (fun t : ℝ => (x,t)) t :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact ((hf _ hx _ ht).comp (f:=fun t : ℝ => (x,t)) hh).continuousWithinAt

/-- The compact interval formulation avoids measurability issues away from the chord. -/
theorem section_integrable (h : ContinuousOn f (Icc (0:ℝ) 1)) :
    Integrable f (volume.restrict (Ioc 0 1)) :=
  (h.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self

/-- In a compact neighbourhood a continuous derivative gives a uniform integrable bound. -/
theorem parameter_rule
    (h : ∀ᶠ x in 𝓝 s, ∀ t ∈ Icc (0:ℝ) 1,
      ContinuousAt (Function.uncurry L₁) (x,t) ∧ ContinuousAt (Function.uncurry N₁) (x,t) ∧
      HasDerivAt (fun y => L₁ y t) (N₁ x t) x) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..1, L₁ x t) (∫ t in (0:ℝ)..1, N₁ s t) s := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let J := Metric.closedBall s r
  have hj : J ∈ 𝓝 s := Metric.closedBall_mem_nhds s hr
  have hs : s ∈ J := mem_of_mem_nhds hj
  have hl : ∀ x ∈ J, ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt (Function.uncurry L₁) (x,t) :=
    fun x hx t ht => (hh hx t ht).1
  have hn : ∀ x ∈ J, ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt (Function.uncurry N₁) (x,t) :=
    fun x hx t ht => (hh hx t ht).2.1
  have hc : ContinuousOn (Function.uncurry N₁) (J ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (hn _ hp.1 _ hp.2).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=L₁) (F':=N₁)
    (μ:=volume.restrict (Ioc 0 1)) (bound:=fun _ => C) hj ?_
    (section_integrable (section_on hl hs))
    (section_integrable (section_on hn hs)).aestronglyMeasurable ?_ ?_ ?_).2
  · exact eventually_of_mem hj fun x hx =>
      (section_integrable (section_on hl hx)).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx =>
      hC (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩
  · exact (continuousOn_const (c:=C)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx =>
    (hh hx t (Ioc_subset_Icc_self ht)).2.2

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
