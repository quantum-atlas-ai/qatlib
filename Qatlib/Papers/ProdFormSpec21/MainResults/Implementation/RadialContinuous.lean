/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the integral over the chord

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
variable {L₁ : ℝ → ℝ → Matrix (Fin D) (Fin D) ℂ}

/-- Joint continuity on a neighbourhood times the closed unit interval suffices. -/
theorem parameter_continuous
    (h : ∀ᶠ x in 𝓝 s, ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt (Function.uncurry L₁) (x,t)) :
    ContinuousAt (fun x => ∫ t in (0:ℝ)..1, L₁ x t) s := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let J := Metric.closedBall s r
  have hj : J ∈ 𝓝 s := Metric.closedBall_mem_nhds s hr
  have hs : s ∈ J := mem_of_mem_nhds hj
  have hl : ∀ x ∈ J, ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt (Function.uncurry L₁) (x,t) :=
    fun _ hx => hh hx
  have hc : ContinuousOn (Function.uncurry L₁) (J ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (hl _ hp.1 _ hp.2).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine continuousAt_of_dominated (F:=L₁) (bound:=fun _ => C) ?_ ?_ ?_ ?_
  · exact eventually_of_mem hj fun x hx =>
      (section_integrable (section_on hl hx)).aestronglyMeasurable
  · exact eventually_of_mem hj fun x hx =>
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        hC (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩
  · exact (continuousOn_const (c:=C)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  have hp : ContinuousAt (fun x : ℝ => (x,t)) s :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact (hl s hs t (Ioc_subset_Icc_self ht)).comp (f:=fun x : ℝ => (x,t)) hp

/-- Integral norm bound in the particular interval of length one. -/
theorem norm_average (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ b) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ b := by
  have hh : ∀ t ∈ uIoc (0:ℝ) 1, ‖f t‖ ≤ b := by
    rw [uIoc_of_le zero_le_one]
    exact fun t ht => h t (Ioc_subset_Icc_self ht)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
