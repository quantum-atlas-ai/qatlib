/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Cosine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strengthened two-bin estimate and a third bin next to frequency zero
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)

variable {u x d f t : ℝ}

/-- The scalar lower bound for the kernel at nonzero signed offset `d`. -/
def sincSq (d : ℝ) := sin (pi*d)^2 / (pi^2 * d^2)

/-- The extra margin beyond `8/π²` depends quadratically on the distance
from a tie. This compensates for unequal branch probabilities. -/
theorem two_bins (hu : |d-1/2| ≤ 1/4) :
    envelope (d-1/2) ≤ sincSq d + sincSq (d-1) := by
  let u := d-1/2
  have ht : u^2 ≤ 1/16 := quarter_sq hu
  have hp : 0 < d := by linarith [(abs_le.mp hu).1]
  have hn : d-1 < 0 := by linarith [(abs_le.mp hu).2]
  have hm : 0 < 1-4*u^2 := by linarith
  have h₀ : 0 ≤ envelope u := by unfold envelope; positivity
  have h₁ := mul_le_mul_of_nonneg_right pi_sq
    (mul_nonneg (sq_nonneg (1-4*u^2)) h₀)
  have h₂ := polynomial (sq_nonneg u) ht
  have h₃ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (lower_nonneg hu) (sine_lower hu) 2)
    (show 0 ≤ 8*(1+4*u^2) by positivity)
  have he : sincSq d + sincSq (d-1) =
      8*sin (pi*d)^2*(1+4*u^2) / (pi^2*(1-4*u^2)^2) := by
    unfold sincSq
    rw [mul_sub pi d 1, mul_one, Real.sin_sub_pi, neg_sq]
    field_simp [hn.ne]
    unfold u
    ring
  rw [he]
  apply (le_div_iff₀ (by positivity)).mpr
  change envelope u * _ ≤ _
  change lowerCos u^2 * _ ≤ _ at h₃
  unfold lowerCos at h₃
  unfold envelope at h₁ ⊢
  linarith only [h₁,h₂,h₃]

/-- When the peak lies between zero and one, the reflected unit label is
also allowed. Its extra contribution controls the entire edge interval. -/
theorem three_bins (hu : |d-1/2| ≤ 1/4) :
    4/5 + 1/(40*d) < sincSq d + sincSq (d-1) + sincSq (d+1) := by
  have hd : 0 < d := by linarith [(abs_le.mp hu).1]
  have hh := edge_polynomial (abs_le.mp hu).1 (abs_le.mp hu).2
  have h₀ : 0 ≤ 1-5*(d-1/2)^2 := by linarith [quarter_sq hu]
  have h₁ := pow_le_pow_left₀ h₀ (coarse_cos.trans (sine_lower hu)) 2
  have h₂ : 1/10*(1-5*(d-1/2)^2)^2 / (d+1)^2 ≤ sincSq (d+1) := by
    rw [sincSq, mul_add, mul_one, Real.sin_add_pi, neg_sq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ht := mul_le_mul_of_nonneg_right
      (show pi^2 ≤ 10 by linarith [pi_sq]) (sq_nonneg (1-5*(d-1/2)^2))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [h₁,ht]
  apply lt_of_lt_of_le _ (add_le_add (two_bins hu) h₂)
  unfold envelope
  field_simp
  linarith only [hh]

end Qatlib.Papers.QCounting98.MainResults.Conditional
