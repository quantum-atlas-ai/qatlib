/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Actual

@[expose] public section

/-!
# Orthogonality of the mean modes for the weighted metric
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Word Modes
open Real (pi sqrt)

/-- The sesquilinear form carried by the two reference components. -/
def pair (w : ℝ) (x y a b : ℂ) : ℂ :=
  w * star x * a + (1 - (w:ℂ)) * star y * b

/-- Unit phases have conjugate inverse. -/
theorem unit (θ : ℝ) : star (phase θ) * phase θ = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    phase_norm,one_pow,Complex.ofReal_one]

private theorem affine (w β : ℝ) (x y a b : ℂ) :
    let r := (1-phase β) * ((w:ℂ) * x + (1-w) * y)
    let s := (1-phase β) * ((w:ℂ) * a + (1-w) * b)
    pair w (r-x) (r-y) (s-a) (s-b) = pair w x y a b := by
  intro r s
  have hw : star (w:ℂ) = w := by rw [Complex.star_def,Complex.conj_ofReal]
  have hr : star r = (1-star (phase β)) * ((w:ℂ)*star x+(1-w)*star y) := by
    unfold r
    simp only [star_mul,star_add,star_sub,star_one,hw]
    ring
  unfold pair
  rw [star_sub,star_sub,hr]
  unfold s
  linear_combination (((w:ℂ)*star x+(1-w)*star y)*((w:ℂ)*a+(1-w)*b)) * unit β

/-- The two-by-two matrix is unitary with respect to the weighted metric. -/
theorem isometry (w β γ : ℝ) (x y a b : ℂ) :
    pair w (aa β γ w*x + bb β w*y) (cc β γ w*x + dd β w*y)
      (aa β γ w*a + bb β w*b) (cc β γ w*a + dd β w*b) = pair w x y a b := by
  have h (x y : ℂ) :
      aa β γ w*x + bb β w*y =
        (1-phase β) * ((w:ℂ)*(phase γ*x)+(1-w)*y) - phase γ*x ∧
      cc β γ w*x + dd β w*y =
        (1-phase β) * ((w:ℂ)*(phase γ*x)+(1-w)*y) - y := by
    unfold aa bb cc dd
    constructor <;> ring
  rw [(h x y).1,(h x y).2,(h a b).1,(h a b).2,affine]
  unfold pair
  rw [star_mul]
  linear_combination ((w:ℂ)*star x*a) * unit γ

end Qatlib.Papers.RecurGrover00.MainResults.Profile
