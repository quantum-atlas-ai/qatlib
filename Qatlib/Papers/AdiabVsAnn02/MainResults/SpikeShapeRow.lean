/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite comparison inequality at and away from the spike

Inside the window the exact second difference supplies the required
constant correction. In the outer region a supporting line controls
both directions, including the last lattice point in the transition.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

variable {R x a b : ℝ}

private theorem near (hR : 64 ≤ R) (hx : 0 ≤ x) (hh : x+1 ≤ R)
    (h : a-b=x) (ht : R^2/4 ≤ a+b) :
    (1-40/R)*shape R x ≤
      a*(shape R x-shape R (x-1))+b*(shape R x-shape R (x+1)) := by
  have hp : 0 < R := by linarith
  have he : a*(shape R x-shape R (x-1))+b*(shape R x-shape R (x+1)) =
      shape R x - 4 + 16/R^2*(a+b-x^2) := by
    rw [cap hp (by linarith : x ≤ R),cap hp (by linarith : x-1 ≤ R),cap hp hh]
    rw [show a=x+b by linarith]
    ring
  have hl : 4 ≤ 16/R^2*(a+b) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have hu : 16/R^2*x^2 ≤ 40/R*shape R x := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (shape_lower hR hx) hp.le,
      mul_le_mul_of_nonneg_left (show x ≤ R by linarith) hx,hp,sq_nonneg x]
  rw [he]
  linarith only [hu,hl]

/-- Both neighbors are covered uniformly, with a possible zero
coefficient at either boundary. Here a and b are the inward and
outward rates as measured from the exceptional layer. -/
theorem shape_step (hR : 64 ≤ R) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a-b=x) (ht : R^2/4 ≤ a+b) :
    (1-40/R)*shape R x ≤
      a*(shape R x-shape R (x-1))+b*(shape R x-shape R (x+1)) := by
  rcases le_total (x+1) R with hh|hh
  · exact near hR hx hh h ht
  apply (far hR hx hh).trans
  have h₁ := mul_le_mul_of_nonneg_left (tangent R x (x-1)) ha
  have h₂ := mul_le_mul_of_nonneg_left (tangent R x (x+1)) hb
  linarith only [h₁,h₂,congrArg (fun z => slopeAt R x*z) h]

/-- At the central node the physical height 3m, with the scale
2s factored out, pays for both outgoing edges. -/
theorem shape_center (hR : 64 ≤ R) {m : ℝ} (hm : 1 ≤ m) :
    (1-40/R)*shape R 0 ≤
      3*m/2*(shape R 0-shape R 1)+3*m/2*shape R 0 := by
  have hp : 0 < R := by linarith
  have h₀ : shape R 0 = 4 := by rw [cap hp hp.le]; ring
  have h₁ : shape R 1 ≤ 5 := by
    rw [cap hp (by linarith)]
    linarith [show 0 ≤ 16/R^2 by positivity]
  rw [h₀]
  linarith only [hm,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ m),
    show 0 ≤ 40/R by positivity]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
