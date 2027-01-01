/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Slopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic domination on the scale of a moving layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Along an ultrafilter an unbounded quantity has vanishing reciprocal. -/
theorem small_inverse (h : ¬Limited U Z) : Tendsto (fun n => 1/Z n) U (𝓝 0) := by
  apply goes_zero (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (unlimited h))
  filter_upwards with n
  rw [abs_div,abs_one]

/-- Vanishing squares force vanishing scalars. -/
theorem small_square (h : Tendsto (fun n => F n^2) U (𝓝 0)) : Tendsto F U (𝓝 0) := by
  apply goes_zero (G := fun n => √(F n^2))
  · simpa only [sqrt_zero] using h.sqrt
  exact Eventually.of_forall fun _ => (sqrt_sq_eq_abs _).symm.le

/-- If a nonnegative quadratic term can be compensated by a bounded linear
perturbation along an unbounded displacement, its coefficient tends to zero. -/
theorem quadratic_vanish (hz : ¬Limited U Z) (hg : Limited U G) (hf : ∀ᶠ n in U, 0 ≤ F n)
    (he : ∀ᶠ n in U, F n*Z n^2+G n*Z n ≤ r) :
    Tendsto F U (𝓝 0) := by
  have hi := small_inverse hz
  have hh := ((hi.pow 2).const_mul r).sub (hg.vanish hi)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hh
  apply squeeze_zero' hf _ hh
  filter_upwards [he,(unlimited hz).eventually (eventually_gt_atTop 0)] with n hn hp
  have ht := abs_pos.mp hp
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,mul_one,le_sub_iff_add_le]
  rw [le_div_iff₀ (sq_pos_of_ne_zero ht),add_mul]
  rwa [show G n/Z n*Z n^2 = G n*Z n by field_simp]

/-- Removing a convergent positive coefficient from a vanishing product. -/
theorem vanish_cancel (hg : Tendsto G U (𝓝 b)) (hb : 0 < b)
    (h : Tendsto (fun n => G n*F n) U (𝓝 0)) : Tendsto F U (𝓝 0) := by
  have he := h.div hg hb.ne'
  rw [zero_div] at he
  apply he.congr'
  filter_upwards [hg.eventually (lt_mem_nhds hb)] with n hn
  exact mul_div_cancel_left₀ _ (ne_of_gt hn)

/-- A variable must vanish if its product with an unbounded one
vanishes along the same ultrafilter. -/
theorem vanish_large (hz : ¬Limited U Z) (h : Tendsto (fun n => Z n*F n) U (𝓝 0)) :
    Tendsto F U (𝓝 0) := by
  apply ((limited h).vanish (small_inverse hz)).congr'
  filter_upwards [(unlimited hz).eventually (eventually_gt_atTop 0)] with n hn
  have hp := abs_pos.mp hn
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
