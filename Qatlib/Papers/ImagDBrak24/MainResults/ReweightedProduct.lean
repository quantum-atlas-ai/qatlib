/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.SourceModel
public import Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder

@[expose] public section

/-!
# Reweighting the four-pulse commutator

Equation (212) of arXiv:2412.04554v2 rescales the two generators
by reciprocal positive factors. The target exponential is unchanged,
while the double commutators acquire the factors themselves.
We give a finite error bound and a right-hand asymptotic statement
without assuming the constant printed in Equation (213).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ReweightedProduct

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Topology Asymptotics
open Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ℝ}

/-- The four exponentials with the two duration multipliers in Equation (212). -/
def scaled (A B : Matrix ι ι ℂ) (α β s : ℝ) : Matrix ι ι ℂ :=
  groupProduct (Real.sqrt (β / α) • A) (Real.sqrt (α / β) • B) s

private theorem factor (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    Real.sqrt (α * β * s) * α⁻¹ = Real.sqrt s * Real.sqrt (β / α) := by
  rw [Real.sqrt_mul (mul_pos hα hβ).le, Real.sqrt_mul hα.le, Real.sqrt_div hβ.le]
  have ha : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp
  ring_nf
  rw [Real.sq_sqrt hα.le, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem scale_generator (A : Matrix ι ι ℂ) (r t u v : ℝ) (h : r * u = t * v) :
    ((r : ℂ) * Complex.I) • (u • A) = ((t : ℂ) * Complex.I) • (v • A) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, smul_smul]
  have he : (r : ℂ) * u = (t : ℂ) * v := by exact_mod_cast h
  rw [mul_right_comm (r : ℂ), mul_right_comm (t : ℂ)]
  change (((r : ℂ) * u) * Complex.I) • A = (((t : ℂ) * v) * Complex.I) • A
  rw [he]

/-- The rescaled-time and the rescaled-generator words coincide exactly. -/
theorem rescale (A B : Matrix ι ι ℂ) (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    groupProduct (α⁻¹ • A) (β⁻¹ • B) (α * β * s) = scaled A B α β s := by
  have ha := scale_generator A _ _ _ _ (factor hα hβ s)
  have hb := scale_generator B _ _ _ _ (factor hβ hα s)
  rw [mul_comm β α] at hb
  simp only [scaled, groupProduct, neg_smul, ha, hb]

omit [DecidableEq ι] in
private theorem bracket_scale (A B : Matrix ι ι ℂ) (x y : ℝ) :
    commutator (x • A) (y • B) = (x * y) • commutator A B := by
  simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  rw [mul_comm y x]

omit [DecidableEq ι] in
/-- The target generator is unchanged. -/
theorem same_bracket (A B : Matrix ι ι ℂ) (hα : 0 < α) (hβ : 0 < β) :
    commutator (Real.sqrt (β / α) • A) (Real.sqrt (α / β) • B) = commutator A B := by
  rw [bracket_scale, ← Real.sqrt_mul (by positivity),
    show β / α * (α / β) = 1 by field_simp, Real.sqrt_one, one_smul]

/-- The double brackets scale in the same direction as the outer generator. -/
theorem nested_scales (A B : Matrix ι ι ℂ) (hα : 0 < α) (hβ : 0 < β) :
    let X := Real.sqrt (β / α) • A
    let Y := Real.sqrt (α / β) • B
    ‖commutator X (commutator X Y)‖ =
      Real.sqrt (β / α) * ‖commutator A (commutator A B)‖ ∧
    ‖commutator Y (commutator X Y)‖ =
      Real.sqrt (α / β) * ‖commutator B (commutator A B)‖ := by
  dsimp only
  rw [same_bracket A B hα hβ]
  simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), and_self]

/-- A valid explicit bound on the full unit step interval. -/
theorem scaled_error (A B : Matrix ι ι ℂ) (hα : 0 < α) (hβ : 0 < β)
    {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    let M := 2 * (Real.sqrt (β / α) * ‖A‖ + Real.sqrt (α / β) * ‖B‖)
    let D := ‖commutator A B‖
    ‖scaled A B α β s - exp ((-s) • commutator A B)‖ ≤
      (Real.exp M * M ^ 3 / 6 + Real.exp D * D ^ 2 / 2) * s ^ ((3 : ℝ) / 2) := by
  have he := group_error (Real.sqrt (β / α) • A) (Real.sqrt (α / β) • B) hs hu
  have hc := same_bracket A B hα hβ
  unfold commutator at hc
  simpa only [scaled, commutator, hc, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using he

/-- Equation (212) for each fixed pair of positive scales. -/
theorem reweighted_order (A B : Matrix ι ι ℂ) (hα : 0 < α) (hβ : 0 < β) :
    (fun s : ℝ => groupProduct (α⁻¹ • A) (β⁻¹ • B) (α * β * s) -
      exp ((-s) • commutator A B)) =O[𝓝[≥] 0] (fun s => s ^ ((3 : ℝ) / 2)) := by
  have he := (product_orders (Real.sqrt (β / α) • A) (Real.sqrt (α / β) • B)).1
  have hc := same_bracket A B hα hβ
  unfold commutator at hc
  simp only [hc] at he
  simpa only [rescale A B hα hβ, scaled, commutator] using he

end Qatlib.Papers.ImagDBrak24.MainResults.ReweightedProduct
