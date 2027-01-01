/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Joint.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Quantitative tails for the actual random-instance experiment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Joint

variable {n : ℕ}

open Real (pi)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Incidence

variable (T : Finset (Triple n)) (γ : ℝ)

/-- Probability that a random equation assignment and a single measurement
give at least the requested number of satisfied equations. -/
def success (b : ℝ) := (law T γ).expect fun z =>
  if b ≤ score T z then 1 else 0

/-- The actual success probability is nonnegative. -/
theorem success_nonneg (b : ℝ) : 0 ≤ success T γ b := by
  refine Finset.sum_nonneg fun z _ => mul_nonneg ((law T γ).nonneg z) ?_
  exact ite_nonneg zero_le_one le_rfl

/-- Raising the target can only reduce the success probability. -/
theorem antitone : Antitone (success T γ) := by
  intro a b h
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((law T γ).nonneg z)
  by_cases hb : b ≤ score T z
  · simp [hb,h.trans hb]
  · simp only [ite_eq_right hb]
    split <;> norm_num

/-- Complementary tail for comparison to Equation (54). -/
theorem below (b : ℝ) :
    1 - success T γ b =
      (law T γ).expect (fun z => if score T z < b then 1 else 0) := by
  rw [sub_eq_iff_eq_add,success,FinDist.expect,FinDist.expect,← Finset.sum_add_distrib]
  conv => lhs; rw [← (law T γ).sum_one]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases lt_or_ge (score T z) b with h|h
  · simp [h,not_le.mpr h]
  · simp [h,not_lt.mpr h]

variable {D : ℕ}

/-- Probability of exceeding a threshold strictly above the joint mean. -/
theorem upper (hb : bounded T D) {t b : ℝ} (ht : 0 < t)
    (h : (law T γ).expect (score T) + t ≤ b) :
    success T γ b ≤ T.card * spread D / t^2 := by
  let P := law T γ
  let μ := P.expect (score T)
  have hm := finite_markov P.prob (fun z => (score T z - μ)^2)
    P.nonneg (fun _ => sq_nonneg _) (t^2) (sq_pos_of_pos ht)
  refine le_trans ?_ (hm.trans (div_le_div_of_nonneg_right (variance T γ hb) (sq_nonneg _)))
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z)
  by_cases hz : b ≤ score T z
  · have he : t^2 ≤ (score T z - μ)^2 :=
      pow_le_pow_left₀ ht.le (by change t ≤ _ - P.expect _; linarith only [h,hz]) _
    simp [he,hz]
  · simp only [ite_eq_right hz]
    split <;> norm_num

/-- Success bound for any target below the mean by a positive margin. -/
theorem lower (hb : bounded T D) {t b : ℝ} (ht : 0 < t)
    (h : b ≤ (law T γ).expect (score T) - t) :
    1 - T.card * spread D / t^2 ≤ success T γ b := by
  rw [sub_le_comm]
  refine (sub_le_sub_left (antitone T γ h) _).trans ?_
  rw [below]
  exact (chebyshev_tail (law T γ).prob (score T) (law T γ).nonneg
    ((law T γ).expect (score T)) t ht).trans
    (div_le_div_of_nonneg_right (variance T γ hb) (sq_nonneg _))

end Qatlib.Papers.QAOABddOcc14.MainResults.Joint
