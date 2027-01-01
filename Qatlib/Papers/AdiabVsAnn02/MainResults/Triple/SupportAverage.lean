/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Trials
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar support inequalities hold in finite-vector averages
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking
variable {x : Fin (n+1) → ℝ} {a b : ℝ}

private theorem average_lower (hx : ∑ i, (x i)^2 = 1) {f : ℝ → ℝ}
    (h : ∀ i, x i ≠ 0 → a ≤ f (position n i.val)) : a ≤ avg x f := by
  calc
    _ = ∑ i, (x i)^2*a := by rw [← sum_mul,hx,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : x i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)

private theorem avg_penalty (q : ℕ) (hx : ∑ i, (x i)^2 = 1) (z s b : ℝ) :
    avg x (fun u => z*margin q s u+b*(V q s u-bottom q s)) =
      z*(reference q s-s*avg x (gSym q))+b*(avg x (V q s)-bottom q s) := by
  have hr : reference q s = ∑ i, (x i)^2*reference q s := by rw [← sum_mul,hx,one_mul]
  have he : bottom q s = ∑ i, (x i)^2*bottom q s := by rw [← sum_mul,hx,one_mul]
  calc
    _ = z*((∑ i, (x i)^2*reference q s)-s*avg x (gSym q))+
        b*(avg x (V q s)-(∑ i, (x i)^2*bottom q s)) := by
      rw [avg,avg,avg,mul_sum,← sum_sub_distrib,← sum_sub_distrib,
        mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold margin; ring
    _ = _ := by rw [← hr,← he]

/-- Lower envelope and left-support inequality for any normalized
finite vector supported at or below the cut. -/
theorem left_tilt (H : Supports q a b) (hn : 0 < n) (hs : s ∈ Set.Icc (0:ℝ) (9/10))
    (hx : ∑ i, (x i)^2 = 1) (hl : ∀ i, cut n < i.val → x i = 0) :
    a ≤ reference q s-s*avg x (gSym q)+b*(avg x (V q s)-bottom q s) := by
  rw [← one_mul (reference q s-s*avg x (gSym q)),← avg_penalty q hx]
  refine average_lower hx fun i hi => ?_
  rw [one_mul]
  apply (H s hs _ (position_bounds hn (Nat.le_of_lt_succ i.isLt))).1
  have h : i.val ≤ cut n := le_of_not_gt (fun h => hi (hl _ h))
  unfold cut at h
  rw [position,div_le_iff₀ (by positivity)]
  linarith only [show (80:ℝ)*i.val ≤ 37*n by exact_mod_cast (show 80*i.val ≤ 37*n by omega)]

/-- The sign is reversed for a vector supported above the cut. -/
theorem right_tilt (H : Supports q a b) (hn : 0 < n) (hs : s ∈ Set.Icc (0:ℝ) (9/10))
    (hx : ∑ i, (x i)^2 = 1) (hr : ∀ i, i.val ≤ cut n → x i = 0) :
    a ≤ -(reference q s-s*avg x (gSym q))+b*(avg x (V q s)-bottom q s) := by
  rw [← neg_one_mul (reference q s-s*avg x (gSym q)),← avg_penalty q hx]
  refine average_lower hx fun i hi => ?_
  rw [neg_one_mul]
  apply (H s hs _ (position_bounds hn (Nat.le_of_lt_succ i.isLt))).2
  have h : cut n < i.val := lt_of_not_ge (fun h => hi (hr _ h))
  unfold cut at h
  rw [position,le_div_iff₀ (by positivity)]
  linarith only [show (37:ℝ)*n ≤ 80*i.val by exact_mod_cast (show 37*n ≤ 80*i.val by omega)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
