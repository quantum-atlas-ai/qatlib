/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Moments
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Resolvent
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Skew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ground vector differs from an explicit multiple of the tent

Subtracting the value at the exceptional layer times the tent cancels
the singular term in the eigen-equation. The shifted-generator bound
and reflection control the two remaining components of this error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Discrepancy after canceling the single-site source. -/
def error (m : ℕ) (f : ℕ → ℝ) (w : ℕ) := f w - f m * tent m w

private theorem residual_error (m : ℕ) (f : ℕ → ℝ) (w : ℕ) :
    residual m (error m f) w = residual m f w - f m * residual m (tent m) w := by
  unfold residual generator error
  ring

variable {m : ℕ} {f : ℕ → ℝ} {z : ℝ}

private theorem cancel (hm : 0 < m) (h : Equation m z f) {w : ℕ} (hw : w ≤ 4*m) :
    residual m (error m f) w = -z * f w := by
  rw [residual_error,kink hm,residual,h w hw]
  by_cases he : w=m <;> simp only [he,ite_true,ite_false] <;> ring

private theorem energy (hm : 0 < m) (h : Equation m z f) (hf : pairing m f f = 1) :
    average (4*m) (1/4) (fun w => residual m (error m f) w ^ 2) = z^2 := by
  calc
    _ = z^2 * pairing m f f := by
      rw [pairing,average,average,mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [cancel hm h (Nat.le_of_lt_succ (mem_range.mp hw))]
      ring
    _ = _ := by rw [hf,mul_one]

private theorem projection (h : Equation m z f) (hz : 0 < z) :
    pairing m (error m f) (mode m) = -f m * skew m := by
  calc
    _ = pairing m f (mode m) - f m * skew m := by
      simp only [pairing,mode,error,skew,average,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [orthogonal h hz];ring

/-- The normalized error energy is at most the squared scaled gap
plus three times the squared value of the ground function at the wall. -/
theorem error_bound (hm : 0 < m) (h : Equation m z f) (hz : 0 < z)
    (hf : pairing m f f = 1) :
    pairing m (error m f) (error m f) ≤ z^2 + 3*f m ^ 2 := by
  have he := shifted quarter (4*m) (error m f)
  rw [variance_quarter,show (((4*m:ℕ):ℝ) * (1/4:ℝ)) = (m:ℝ) by push_cast;ring] at he
  change 3*(m:ℝ)/4 * (average (4*m) (1/4) (fun w => error m f w ^ 2) -
      average (4*m) (1/4) (fun w => residual m (error m f) w ^ 2)) ≤
      pairing m (error m f) (mode m)^2 at he
  rw [energy hm h hf,projection h hz,mul_pow,neg_sq] at he
  rw [pairing]
  simp only [← sq]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left (skew_sq hm) (sq_nonneg (f m)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (f m))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
