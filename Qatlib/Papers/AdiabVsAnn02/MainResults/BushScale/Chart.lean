/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Least-squares intercept after calibrating the axes in Figure 10
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Inertia.Plot

/-- The inverse cube-root axis runs from 0.08 to 0.16. -/
def chartX (x : ℕ) := 0.08+0.08*((x:ℝ)-167259)/312433

/-- The scaled-gap axis runs from 0.602 to 0.620. -/
def chartY (y : ℕ) := 0.602+0.018*((y:ℝ)-449318)/246459

/-- Vertical squared loss on the calibrated marker coordinates. -/
def chartLoss (a b : ℝ) : Data → ℝ
  | [] => 0
  | (x,y)::l => (chartY y-a*chartX x-b)^2+chartLoss a b l

/-- Express a physical slope in drawing coordinates. -/
def rawSlope (a : ℝ) := a*0.08/312433*246459/0.018

/-- Express a physical intercept in drawing coordinates. -/
def rawConstant (a b : ℝ) := (a*chartX 0+b-chartY 0)*246459/0.018

/-- The affine calibration introduces only a fixed scaling into
the squared errors in drawing coordinates. -/
theorem chart_calibration (a b : ℝ) (l : Data) :
    chartLoss a b l = (0.018/246459:ℝ)^2*loss (rawSlope a) (rawConstant a b) l := by
  induction l with
  | nil => simp [chartLoss,loss]
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    rw [chartLoss,ih,loss,mul_add]
    congr 1
    simp only [rawSlope,rawConstant,chartX,chartY,Nat.cast_zero]
    ring

/-- The normal equations determine both coefficients when the abscissae
have positive spread. -/
theorem unique_line {s : Sums} {a b : ℝ} (hn : 0 < (s.n:ℝ))
    (hp : 0 < (s.n:ℝ)*s.xx-(s.x:ℝ)^2)
    (h₁ : a*s.xx+b*s.x = s.xy) (h₂ : a*s.x+b*s.n = s.y) (c d : ℝ) :
    poly s a b ≤ poly s c d ∧ (poly s a b = poly s c d → c = a ∧ d = b) := by
  obtain ⟨hl,he⟩ := fit hn hp h₁ h₂ c d
  refine ⟨hl,fun h => ⟨he h,?_⟩⟩
  rw [he h] at h
  have hh : (s.n:ℝ)*(d-b)^2 = 0 := by
    unfold poly at h
    linarith only [h,congrArg (fun t => t*(d-b)) h₂]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hn.ne'))

/-- The reported intercept belongs to a globally minimizing line, and
every other line with equal loss must have that same intercept. -/
def FitsAt (l : Data) (b : ℝ) :=
  ∃ a : ℝ, ∀ c d : ℝ, chartLoss a b l ≤ chartLoss c d l ∧
    (chartLoss a b l = chartLoss c d l → d = b)

/-- Return the raw normal-equation solution to the calibrated axes. -/
theorem chart_fit {l : Data} {u v : ℝ} (h : ∀ x y : ℝ,
    poly (sums l) u v ≤ poly (sums l) x y ∧
      (poly (sums l) u v = poly (sums l) x y → x = u ∧ y = v)) :
    FitsAt l (0.602+(v-449318+u*(167259-312433))*0.018/246459) := by
  let a := u*0.018/246459*312433/0.08
  let b := 0.602+(v-449318+u*(167259-312433))*0.018/246459
  have ha : rawSlope a = u := by unfold rawSlope a;ring
  have hb : rawConstant a b = v := by
    simp only [rawConstant,chartX,chartY,a,b,Nat.cast_zero]
    ring
  change FitsAt l b
  refine ⟨a,fun c d => ?_⟩
  rw [chart_calibration,chart_calibration,ha,hb,reduce,reduce]
  obtain ⟨hl,he⟩ := h (rawSlope c) (rawConstant c d)
  have hp : 0 < (0.018/246459:ℝ)^2 := by norm_num
  refine ⟨mul_le_mul_of_nonneg_left hl hp.le,fun heq => ?_⟩
  obtain ⟨hc,hd⟩ := he (mul_left_cancel₀ hp.ne' heq)
  have hca : c = a := by
    calc
      c = rawSlope c*0.018/246459*312433/0.08 := by unfold rawSlope;ring
      _ = a := by rw [hc]
  rw [hca] at hd
  calc
    d = rawConstant a d*0.018/246459-a*chartX 0+chartY 0 := by unfold rawConstant;ring
    _ = b := by rw [hd,← hb];unfold rawConstant;ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
