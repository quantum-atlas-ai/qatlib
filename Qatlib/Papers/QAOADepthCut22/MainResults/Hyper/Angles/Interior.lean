/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Tangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Global optimization on the first slope chart

The slope identity converts the polynomial tangent to one damping
term and two entropy terms. Their linear bounds cancel because the
mixer probabilities sum to one. The comparison is global on the chart.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Real
namespace Shape

private theorem line {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (log a - log b) ≤ a - b := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hb.le).trans_eq
    (by rw [mul_sub,mul_div_cancel₀ _ hb.ne',mul_one])

private theorem log_slope {t x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : exp (-t) * x = z*y) :
    log z = -t + log x - log y := by
  have h := congrArg log he
  rw [log_mul (exp_pos _).ne' hx.ne',log_exp,log_mul hz.ne' hy.ne'] at h
  linarith only [h]

variable {F : Shape} {t x y z w : ℝ}

private theorem log_model (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (hw : 0 < F.A w) :
    log (F.model t x y w) =
      log t - t + log x + F.k * log y + 2 * log (F.A w) := by
  unfold model
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hx.ne',log_mul ht.ne' (exp_pos _).ne',log_exp,log_pow,log_pow]
  push_cast
  ring

variable (r : F.Root z) (h : F.Valid)
include r h

/-- The two probability terms satisfy a shared tangent inequality. -/
theorem mixer_log (hx : 0 < x) (hy : 0 < y) (hs : x+y = 1) :
    F.u z * (log x - log (F.X z)) +
      ((F.k:ℝ) + F.elasticity z) * (log y - log (F.Y z)) ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left (line hx r.X_pos) F.q_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (line hy (r.Y_pos h)) F.q_pos.le
  rw [← mul_assoc,(F.weights z).1] at h₁
  rw [← mul_assoc,(F.weights z).2] at h₂
  have he : F.q * (x - F.X z) + F.q * (y - F.Y z) = 0 := by
    rw [← mul_add,show x-F.X z+(y-F.Y z)=0 by linarith only [hs,F.probabilities z],mul_zero]
  exact (add_le_add h₁ h₂).trans_eq he

/-- Global comparison on the positive interior of the first chart. -/
theorem interior (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (hs : x+y = 1)
    (hw : 0 < w) (hb : w ≤ F.Z) (ha : 0 < F.A w)
    (he : exp (-t) * x = w*y) :
    F.model t x y w ≤ F.peak z := by
  have hp := r.peak_pos h
  have hn : 0 < F.model t x y w := by unfold model;positivity
  apply (log_le_log_iff hn hp).mp
  rw [← r.peak_eq,log_model ht hx hy ha,
    log_model r.T_pos r.X_pos (r.Y_pos h) r.poly]
  have hl := log_tangent r h hw hb ha
  rw [log_slope hx hy hw he,log_slope r.X_pos (r.Y_pos h) r.pos r.slope] at hl
  have hm := mixer_log r h hx hy hs
  have hd := mul_le_mul_of_nonneg_left (line ht r.T_pos) r.denom.le
  rw [← mul_assoc,mul_comm (F.u z),r.reciprocal,one_mul] at hd
  unfold u at hd hm
  linarith only [hl,hm,hd]

/-- Boundary points where a factor vanishes are included. -/
theorem first_chart (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 < y) (hs : x+y = 1)
    (hw : 0 ≤ w) (hb : w ≤ F.Z) (he : exp (-t) * x = w*y) :
    F.model t x y w ≤ F.peak z := by
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,model,zero_mul,zero_mul,zero_mul,zero_mul]
    exact (r.peak_pos h).le
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx,model,mul_zero,zero_mul,zero_mul]
    exact (r.peak_pos h).le
  have hw' : 0 < w := lt_of_le_of_ne hw (fun h' =>
    (mul_pos (exp_pos _) hx).ne (by rw [he,← h',zero_mul]))
  rcases (A_nonneg h hb).eq_or_lt with ha|ha
  · rw [model,← ha,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact (r.peak_pos h).le
  exact interior r h ht hx hy hs hw' hb ha he

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
