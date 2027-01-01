/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Last
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the middle bit in signed and unsigned moments

Insensitivity to the final mixer follows from the unsigned trace.
With one spin measured in the middle, the two required responses
are exactly the ones at final angles 0 and π/4.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Message.OneLayer Real

namespace Terminal

variable {p : ℕ}

/-- A message independent of the middle bit. -/
def Ignores (h : Bits p → ℂ) : Prop := ∀ a z, h (assign a z) = h a

private theorem double (β : Fin p → ℝ) (θ : ℝ) (h : Bits (p+1) → ℂ)
    (hh : Ignores h) {j l : Pos (p+1)} (hj : j ≠ middle (p+1)) (hl : l ≠ middle (p+1)) :
    2 * Hyper.moment (append β θ) h j l =
      ∑ a, (outside β a * (if (ends a).1 = (ends a).2 then 1/2 else 0)) *
        h a * zz (a j) (a l) := by
  unfold Hyper.moment
  rw [← assign_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [split,hh a,off _ _ hj,off _ _ hl,← Finset.sum_mul,← Finset.mul_sum,trace_weight]
  rfl

/-- Every off-center moment is independent of the last mixer. -/
theorem independent (β : Fin p → ℝ) (θ : ℝ) (h : Bits (p+1) → ℂ)
    (hh : Ignores h) {j l : Pos (p+1)} (hj : j ≠ middle (p+1)) (hl : l ≠ middle (p+1)) :
    Hyper.moment (append β θ) h j l = Hyper.moment (append β 0) h j l :=
  mul_left_cancel₀ (two_ne_zero (α := ℂ))
    ((double β θ h hh hj hl).trans (double β 0 h hh hj hl).symm)

private theorem bridge (x y z : Bool) : zz x z = zz x y * zz y z := by
  cases x <;> cases y <;> cases z <;> norm_num [zz,sgn]

private def amp (θ : ℝ) (u : Ends) : ℂ :=
  if u.1 = u.2 then (Real.cos (2*θ) : ℂ)/2 else -Complex.I * (Real.sin (2*θ) : ℂ)/2

private theorem measure (β : Fin p → ℝ) (θ : ℝ) (h : Bits (p+1) → ℂ)
    (hh : Ignores h) {j : Pos (p+1)} (hj : j ≠ middle (p+1)) :
    2 * Hyper.moment (append β θ) h (middle (p+1)) j =
      ∑ a, (outside β a * h a * zz (ends a).1 (a j)) * amp θ (ends a) := by
  unfold Hyper.moment
  rw [← assign_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold amp
  rw [← signed_trace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [split,hh a,on,off _ _ hj]
  change outside β a * _ * h a * zz z (a j) = _
  rw [bridge z (ends a).1 (a j)]
  ring

private theorem resolve (θ : ℝ) (u : Ends) :
    amp θ u = (Real.cos (2*θ) : ℂ) * amp 0 u + (Real.sin (2*θ) : ℂ) * amp (π/4) u := by
  unfold amp
  rw [show 2 * (π/4) = π/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two]
  split <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

/-- Exact harmonic dependence of a measured moment on the final mixer. -/
theorem measured (β : Fin p → ℝ) (θ : ℝ) (h : Bits (p+1) → ℂ)
    (hh : Ignores h) {j : Pos (p+1)} (hj : j ≠ middle (p+1)) :
    Hyper.moment (append β θ) h (middle (p+1)) j =
      (Real.cos (2*θ) : ℂ) * Hyper.moment (append β 0) h (middle (p+1)) j +
      (Real.sin (2*θ) : ℂ) * Hyper.moment (append β (π/4)) h (middle (p+1)) j := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [mul_add,mul_left_comm 2 (Real.cos (2*θ) : ℂ),mul_left_comm 2 (Real.sin (2*θ) : ℂ),
    measure β θ h hh hj,measure β 0 h hh hj,measure β (π/4) h hh hj,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [resolve θ]
  ring

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
