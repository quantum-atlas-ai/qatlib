/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Neighbours
public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Minimum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Decreasing differences on the central arc of the restart example
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


theorem difference (θ : ℝ) (j : ℕ) :
    prob θ (j+1) - prob θ j =
      Real.sin ((4*(j:ℝ)+4)*θ) * Real.sin (2*θ) := by
  let x := (2*(j:ℝ)+1)*θ
  let y := (2*((j+1:ℕ):ℝ)+1)*θ
  have hs : (4*(j:ℝ)+4)*θ = y + x := by unfold x y; push_cast; ring
  have hd : 2*θ = y - x := by unfold x y; push_cast; ring
  change Real.sin y^2 - Real.sin x^2 = _
  rw [hs,hd,Real.sin_add,Real.sin_sub]
  linear_combination
    Real.sin x^2 * Real.sin_sq_add_cos_sq y - Real.sin y^2 * Real.sin_sq_add_cos_sq x

/-- The middle arc is discretely concave up to the budget cutoff.
No monotonicity of the oscillatory tail is assumed. -/
theorem concave {i j : ℕ} (hl : 402 ≤ i) (h : i ≤ j) (hu : j ≤ 709) :
    prob sample (j+1) - prob sample j ≤ prob sample (i+1) - prob sample i := by
  have hp : 0 < sample := by linarith [sample_angle.1]
  have hi : 402 ≤ (i:ℝ) := by exact_mod_cast hl
  have hj : (j:ℝ) ≤ 709 := by exact_mod_cast hu
  have hij : (i:ℝ) ≤ j := by exact_mod_cast h
  rw [difference,difference]
  exact mul_le_mul_of_nonneg_right
    (decreases (by nlinarith [Real.pi_lt_d6,sample_angle.1])
      (by nlinarith [Real.pi_gt_three,sample_angle.2])
      (mul_le_mul_of_nonneg_right (by linarith) hp.le))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [sample_angle.2,Real.pi_gt_three]))

private theorem rise {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (hs : ∀ i : ℕ, a ≤ i → i < b → f i < f (i+1)) : f a < f b := by
  induction b, hab using Nat.le_induction with
  | base => exact hs a le_rfl (by omega)
  | succ b hb ih =>
    exact (ih (fun i hi hi' => hs i hi (by omega))).trans (hs b (by omega) (by omega))

/-- In the central arc the strict brackets at the two neighbours suffice
to exclude each other length, simultaneously for all three clocks. -/
theorem central {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ 1)
    (i : ℕ) (hi : 402 ≤ i) (hi' : i ≤ 709) (hne : i ≠ 596) :
    prob sample i < prob sample 596 / (596+d) * ((i:ℝ)+d) := by
  let m := prob sample 596 / (596+d)
  let f := fun j : ℕ => prob sample j - m * ((j:ℝ)+d)
  have hzero : f 596 = 0 := by
    unfold f m
    push_cast
    rw [div_mul_cancel₀ _ (by linarith : (596:ℝ)+d ≠ 0),sub_self]
  change prob sample i < m * ((i:ℝ)+d)
  rw [← sub_neg]
  change f i < 0
  rw [← hzero]
  rcases lt_or_gt_of_ne hne with h|h
  · apply rise h
    intro j ha hb
    have hd : m < prob sample (j+1) - prob sample j :=
      (slopes hl hu).2.trans_le (concave (by omega) (by omega) (by decide))
    unfold f
    push_cast
    linarith only [hd]
  · suffices hh : -f 596 < -f i by linarith only [hh]
    apply rise (f := fun j => -f j) h
    intro j ha hb
    have hd : prob sample (j+1) - prob sample j < m :=
      (concave (i := 596) (by decide) ha (by omega)).trans_lt (slopes hl hu).1
    unfold f
    push_cast
    linarith only [hd]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
