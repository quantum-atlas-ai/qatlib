/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Gap

@[expose] public section

/-!
# The two complex errors in Eq. (4.14)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

private theorem circle {a b c : ℝ} (z p : ℂ) (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) :
    ‖-z * ((a:ℂ)+p*b) - (-z - p*z*c)‖ ≤ |a-1| + |b-c| := by
  have he : -z * ((a:ℂ)+p*b) - (-z - p*z*c) =
      -z * (((a-1:ℝ):ℂ) + p*((b-c:ℝ):ℂ)) := by push_cast;ring
  rw [he,norm_mul,norm_neg,hz,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hp,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]

/-- Both labeled roots have a linear-in-weight absolute remainder after
their leading square-root shifts. -/
theorem eigen_errors (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    ‖phase (plus β β w) - (-phase β - Complex.I*phase β*(2*sin (β/2)*sqrt w : ℝ))‖ ≤ 4*w ∧
    ‖phase (minus β β w) - (-phase β + Complex.I*phase β*(2*sin (β/2)*sqrt w : ℝ))‖ ≤ 4*w := by
  have hb : |cos (ω β β w)-1| + |sin (ω β β w)-2*sin (β/2)*sqrt w| ≤ 4*w := by
    have hl : sqrt w ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
    linarith only [sine_error hw hu hs,cosine_error β hw hu,
      mul_le_mul_of_nonneg_left hl hw]
  rw [plus_exact,minus_exact]
  constructor
  · exact (circle _ _ (phase_norm β) Complex.norm_I).trans hb
  · simpa only [neg_mul,sub_neg_eq_add,← sub_eq_add_neg] using
      (circle (a := cos (ω β β w)) (b := sin (ω β β w)) (c := 2*sin (β/2)*sqrt w)
        (phase β) (-Complex.I) (phase_norm β) (by simp)).trans hb

end Qatlib.Papers.RecurGrover00.MainResults.Equal
