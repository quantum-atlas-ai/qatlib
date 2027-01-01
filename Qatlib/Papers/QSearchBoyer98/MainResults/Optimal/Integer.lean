/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Slopes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A unique global integer optimum for the million-row example
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


private theorem small (i : ℕ) (hl : 0 < i) (hu : i ≤ 354) :
    prob sample i < 0.00141 * (i:ℝ) := by
  have he : 1 ≤ (i:ℝ) := by exact_mod_cast hl
  have hf : (i:ℝ) ≤ 354 := by exact_mod_cast hu
  have hx : (2*(i:ℝ)+1)^2 ≤ 1421*i := by nlinarith
  have hs : sample^2 < 0.00000096 := by
    nlinarith [sample_angle.1,sample_angle.2]
  refine lt_of_le_of_lt (Real.sin_sq_le_sq (x := (2*(i:ℝ)+1)*sample)) ?_
  rw [mul_pow]
  have hn : 0 ≤ (2*(i:ℝ)+1)^2 := sq_nonneg _
  nlinarith only [he,hx,mul_le_mul_of_nonneg_left hs.le hn]

private theorem shoulder (i : ℕ) (hl : 355 ≤ i) (hu : i ≤ 401) :
    prob sample i < 0.00141 * (i:ℝ) := by
  have he : 355 ≤ (i:ℝ) := by exact_mod_cast hl
  have hf : (i:ℝ) ≤ 401 := by exact_mod_cast hu
  have hp : 0 < sample := by linarith [sample_angle.1]
  have ha : (2*(i:ℝ)+1)*sample ≤ pi/4 := by
    nlinarith [sample_angle.2,Real.pi_gt_d6]
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos,show 0 ≤ (2*(i:ℝ)+1)*sample by positivity])
    (by linarith [Real.pi_pos]) ha
  have h := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (ha.trans (by linarith [Real.pi_pos]))) hs 2
  rw [Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num)] at h
  unfold prob
  linarith

/-- On the entire feasible domain except the proposed integer, success
per unit of cost is strictly smaller. -/
theorem rate {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ 1) (i : ℕ)
    (hi : Allowed sample d i) (hne : i ≠ 596) :
    prob sample i < prob sample 596 / (596+d) * ((i:ℝ)+d) := by
  by_cases hm : 402 ≤ i ∧ i ≤ 709
  · exact central hl hu i hm.1 hm.2 hne
  have hs : (0.00141:ℝ) < prob sample 596 / (596+d) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith [at596.1]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hs.le (by positivity))
  rcases Nat.eq_zero_or_pos i with he|he
  · subst i
    have hc := hi.1.resolve_left (by decide)
    simp only [prob,Nat.cast_zero,mul_zero,zero_add,one_mul,sample_sine]
    linarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hl) (by norm_num))
  by_cases h : i ≤ 354
  · exact small i he h
  by_cases h' : i ≤ 401
  · exact shoulder i (by omega) h'
  have hg : 710 ≤ (i:ℝ) := by exact_mod_cast (show 710 ≤ i by omega)
  exact lt_of_le_of_lt (Real.sin_sq_le_one _) (by linarith only [hg])

/-- Global uniqueness over all integer lengths. This covers the
iteration clock (d = 0), two reads and one verification (d = 1/2),
and a bit oracle with an extra verification (d = 1). -/
theorem unique596 {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ 1) (j : ℕ) :
    Best sample d j ↔ j = 596 := by
  have hp : 0 < prob sample 596 := by linarith [at596.1]
  have he : Allowed sample d 596 := ⟨Or.inl (by decide),hp⟩
  have hs (i : ℕ) (hi : Allowed sample d i) (hne : i ≠ 596) :
      scaled sample d 596 < scaled sample d i := by
    have hr := rate hl hu i hi hne
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith)] at hr
    have h := mul_lt_mul_of_pos_left hr (by linarith [sample_angle.1] : 0 < sample)
    rw [scaled,scaled,div_lt_div_iff₀ hp hi.2]
    push_cast
    linarith only [h]
  constructor
  · intro hj
    by_contra hne
    exact (hs j hj.1 hne).not_ge (hj.2 596 he)
  · rintro rfl
    refine ⟨he,fun i hi => ?_⟩
    by_cases h : i = 596
    · rw [h]
    exact (hs i hi h).le

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
