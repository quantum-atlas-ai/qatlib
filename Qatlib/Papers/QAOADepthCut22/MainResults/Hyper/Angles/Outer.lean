/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Shape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A uniform bound on the remaining angular lobes

Write s for the squared modulus of the damped response. When the
squared imaginary part is at least Z times the squared real part, the
exponential inequality relates t·s to 1−s, where t=4γ².
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

/-- The imaginary part of any power is bounded by its modulus. -/
theorem imag_le (w : ℂ) (q : ℕ) : (w^q).im^2 ≤ (w.re^2 + w.im^2)^q := by
  rw [← Complex.sq_norm_sub_sq_re (w^q),norm_pow,pow_right_comm _ q 2]
  rw [show w.re^2 + w.im^2 = ‖w‖^2 by linarith only [Complex.sq_norm_sub_sq_re w]]
  exact sub_le_self _ (sq_nonneg _)

/-- A cubic maximum that also bounds every higher exponent needed here. -/
theorem cubic {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    (1-s)*s^k ≤ 4/27 := by
  have h : s^k ≤ s^2 := pow_le_pow_of_le_one hs hs' hk
  refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs')).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg (3*s-2)) (show 0 ≤ 3*s+1 by positivity)]

variable {F : Shape} (h : F.Valid)
include h

/-- Outside the small-slope chart the same upper bound applies to
all real phase angles, including the unbounded tails. -/
theorem far {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y = 1) (ht : 0 ≤ t)
    (hz : F.Z*y ≤ Real.exp (-t)*x) :
    F.Z * (t * (y+Real.exp (-t)*x)^(F.k+1)) ≤ (1+F.Z) * (4/27) := by
  let u := Real.exp (-t)*x
  let s := y+u
  have hp := h.zpos
  have hu : 0 ≤ u := by unfold u;positivity
  have hu' : u ≤ x := mul_le_of_le_one_left hx (Real.exp_le_one_iff.mpr (by linarith))
  have hs : 0 ≤ s := add_nonneg hy hu
  have hs' : s ≤ 1 := by unfold s;linarith only [hu',he]
  have htu : t*u ≤ 1-s := by
    have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) hu
    have hr : Real.exp t * u = x := by
      unfold u
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    unfold s
    linarith only [ha,hr,he]
  have hZ : F.Z*s ≤ (1+F.Z)*u := by
    unfold s u
    linarith only [hz]
  have hts : F.Z * t*s ≤ (1+F.Z)*(1-s) := calc
    _ = t * (F.Z*s) := by ring
    _ ≤ t * ((1+F.Z)*u) := mul_le_mul_of_nonneg_left hZ ht
    _ = (1+F.Z) * (t*u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htu (by positivity)
  change F.Z*(t*s^(F.k+1)) ≤ _
  rw [pow_succ]
  calc
    _ = (F.Z*t*s)*s^F.k := by ring
    _ ≤ (1+F.Z)*(1-s)*s^F.k := mul_le_mul_of_nonneg_right hts (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cubic hs hs' h.kmin) (by positivity)

/-- The physical coefficient in the large-slope regime. -/
theorem outer (β γ : ℝ)
    (hz : F.Z * Real.cos (2*β)^2 ≤ Real.exp (-(4*γ^2)) * Real.sin (2*β)^2) :
    F.Z * (2 * F.q * (F.value β γ)^2) ≤ (1+F.Z) * (4/27) := by
  rw [F.value_sq]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (imag_le _ _) (by positivity)) h.zpos.le).trans ?_
  rw [(coordinates _ _).1,imag_sq]
  exact far h (sq_nonneg _) (sq_nonneg _) (Real.sin_sq_add_cos_sq _) (by positivity) hz

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
