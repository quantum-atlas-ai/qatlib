/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict decrease of the actual path functional under a common gap lower bound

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


/-- Pointwise comparison of the interior terms, prior to integrating. -/
theorem weight_difference (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hl : 0 < gap)
    (hs : s ∈ Icc (0:ℝ) 1) :
    weight F G gap y s ≤ weight F G gap x s + (‖F-G‖/2*gain x y)/gap^2 := by
  obtain ⟨_,h₁,h₂⟩ := pointwise hf hg hx hxy hb hs
  have ha := div_le_div_of_nonneg_right h₁ (show 0 ≤ gap^3 by positivity)
  have hc := div_le_div_of_nonneg_right h₂ (sq_nonneg gap)
  unfold weight pathRate
  simp only [div_eq_mul_inv] at ha hc ⊢
  linarith only [ha,hc]

/-- Even if the curvature term increases, its integrated change is smaller than
the improvement supplied by the two endpoint terms. -/
theorem interior (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) :
    (∫ s in (0:ℝ)..1, weight F G gap y s) ≤
    (∫ s in (0:ℝ)..1, weight F G gap x s) + (‖F-G‖/2*gain x y)/gap^2 := by
  have hu := (continuous_weight hf hg hx (earlier hxy hb) gap).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  have hv := (continuous_weight hf hg (hx.trans hxy) hb gap).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  have hh := intervalIntegral.integral_mono_on zero_le_one hv (hu.add intervalIntegrable_const)
    (fun _ hs => weight_difference hf hg hx hxy hb hl hs)
  simpa only [intervalIntegral.integral_add hu intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul] using hh

/-- Quantitative comparison for the actual generator path with a uniform choice of
the gap bound in (22). No hypothesis is imposed on intermediate step sizes. -/
theorem decrease (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) (hm : 0 < M) :
    (‖F-G‖/6*gain x y)/gap^2/M ≤ objective F G M gap x-objective F G M gap y := by
  have h₀ := (pointwise hf hg hx hxy hb (left_mem_Icc.mpr zero_le_one)).1
  have h₁ := (pointwise hf hg hx hxy hb (right_mem_Icc.mpr zero_le_one)).1
  rw [div_le_iff₀' hm,mul_sub,scaled F G hm,scaled F G hm]
  have hv := interior hf hg hx hxy hb hl
  have hd := div_le_div_of_nonneg_right h₀ (sq_nonneg gap)
  have he := div_le_div_of_nonneg_right h₁ (sq_nonneg gap)
  simp only [div_eq_mul_inv] at hv hd he ⊢
  linarith only [hv,hd,he]

/-- Strict decrease on the short-step domain for distinct endpoints. -/
theorem strict (hf : F.IsHermitian) (hg : G.IsHermitian) (h : F ≠ G)
    (hl : 0 < gap) (hm : 0 < M) :
    StrictAntiOn (objective F G M gap) (Timing.allowed F G 1) := by
  intro x hx y hy hxy
  have hh := decrease hf hg hx.1 hxy (short hy.1 hy.2) hl hm
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hp := gain_pos hx.1 hxy
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) hh)

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
