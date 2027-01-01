/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Virtual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact square and the critical layer coordinate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

private theorem circle_form (ha : 0 < a) (hb : 0 < b) (he : a^2+b^2 = 1) (x y : ℝ) :
    quarticForm (a/b) ((1+b)/(2*a)) x y =
      (1+b)/(2*a^2*b)*(x^2-a*x*y+b*y^2)^2 := by
  calc
    _ = (1+b)/(2*a^2*b)*(x^2-a*x*y+b*y^2)^2 +
        (a^2+b^2-1)*(x^4*b+2*x^4-4*x^3*y*a+2*x^2*y^2*b-y^4*b)/(4*a^2*b) := by
      unfold quarticForm
      field_simp
      ring
    _ = _ := by rw [he,sub_self,zero_mul,zero_div,add_zero]

/-- A single exact square holds on both sides of the critical parameter,
including the range where its two real zeros have disappeared. -/
theorem square_form (hs : s ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    valley s u-bottom s (reference s) = multiple s u*reduced s u^2 := by
  obtain ⟨ha,hb,he⟩ := fields hs
  have ht : s/(1-s) = first s/second s := by
    rw [first,second,div_div_div_cancel_right₀ (length_pos _).ne']
  have hc := conjugate_pos ⟨hs.1.le,hs.2⟩ hu (reference_bound hs)
  apply mul_right_cancel₀ hc.ne'
  rw [discriminant hs.2 hu,ht,reference,circle_form ha hb he,sq_sqrt hu.1,
    sq_sqrt (sub_nonneg.mpr hu.2),mul_assoc (first s),← sqrt_mul hu.1]
  unfold multiple reduced span reference
  have hv := hc.ne'
  unfold reference at hv
  field_simp

/-- The normalized fields at the split are twice the common root and its square. -/
theorem at_split : first critical = 2*rootAtSplit ∧ second critical = rootAtSplit^2 := by
  have hz := root_pos
  have he : critical = 2/(rootAtSplit+2) := by
    unfold critical ratioAtSplit
    field_simp
  have ht : rootAtSplit^2 = productAtSplit := sq_sqrt product_pos.le
  have hp : rootAtSplit^4+4*rootAtSplit^2 = 1 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,ht,product_identity]
  have hl : length critical = 1/(rootAtSplit*(rootAtSplit+2)) := by
    apply (sq_eq_sq₀ (length_pos _).le (by positivity)).mp
    rw [length_sq,he]
    field_simp
    linarith only [hp]
  rw [first,second,hl,he]
  constructor <;> field_simp
  ring

/-- Critical square root in the physical layer coordinate. -/
theorem reduced_split (hu : u ∈ Set.Icc (0:ℝ) 1) :
    reduced critical u = factor u rootAtSplit^2*(u-center)^2 := by
  rw [center,← mul_pow,← distance hu root_pos,reduced,at_split.1,at_split.2,
    dev,sub_sq,mul_pow,sq_sqrt hu.1,sq_sqrt (sub_nonneg.mpr hu.2),span,sqrt_mul hu.1]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
