/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-sided modulus with inverse duration as parameter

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


/-- Upper coefficient for the integrated interior terms. -/
def allowance (F G : Matrix (Fin D) (Fin D) ℂ) (gap : ℝ) :=
  ‖F-G‖/2/gap^2 + 21*‖F-G‖^2/gap^3

/-- Pointwise comparison from the earlier duration to the later duration. -/
theorem earlier_weight (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hl : 0 < gap)
    (hs : s ∈ Icc (0:ℝ) 1) :
    weight F G gap x s ≤ weight F G gap y s + allowance F G gap * gain x y := by
  obtain ⟨_,h₁,h₂⟩ := return_terms hf hg hx hxy hb hs
  have ha := div_le_div_of_nonneg_right h₁ (show 0 ≤ gap^3 by positivity)
  have hc := div_le_div_of_nonneg_right h₂ (sq_nonneg gap)
  unfold weight pathRate allowance
  simp only [div_eq_mul_inv] at ha hc ⊢
  linarith only [ha,hc]

/-- The bound survives the entire interpolation interval. -/
theorem earlier_integral (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) :
    (∫ s in (0:ℝ)..1, weight F G gap x s) ≤
    (∫ s in (0:ℝ)..1, weight F G gap y s) + allowance F G gap * gain x y := by
  have hu := (continuous_weight hf hg hx (earlier hxy hb) gap).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  have hv := (continuous_weight hf hg (hx.trans hxy) hb gap).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  have hh := intervalIntegral.integral_mono_on zero_le_one hu (hv.add intervalIntegrable_const)
    (fun _ hs => earlier_weight hf hg hx hxy hb hl hs)
  simpa only [intervalIntegral.integral_add hv intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul] using hh

/-- Constant for the whole functional, including both endpoint contributions. -/
def modulus (F G : Matrix (Fin D) (Fin D) ℂ) (M gap : ℝ) :=
  (4*‖F-G‖/gap^2 + allowance F G gap)/M

/-- Together with the lower bound this gives a two-sided estimate for every
change of time in the short-step domain. -/
theorem increase (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) (hm : 0 < M) :
    objective F G M gap x-objective F G M gap y ≤ modulus F G M gap * gain x y := by
  have h₀ := (return_terms hf hg hx hxy hb (left_mem_Icc.mpr zero_le_one)).1
  have h₁ := (return_terms hf hg hx hxy hb (right_mem_Icc.mpr zero_le_one)).1
  rw [modulus,div_mul_eq_mul_div,le_div_iff₀' hm,mul_sub,scaled F G hm,scaled F G hm]
  have hv := earlier_integral hf hg hx hxy hb hl
  have hd := div_le_div_of_nonneg_right h₀ (sq_nonneg gap)
  have he := div_le_div_of_nonneg_right h₁ (sq_nonneg gap)
  simp only [div_eq_mul_inv] at hv hd he ⊢
  linarith only [hv,hd,he]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
