/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Discount
public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.ExampleAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Four reached windows at the first critical stage
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Critical

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount

variable {I : Type*} [Fintype I] [DecidableEq I]
open Optimal

variable {A : Finset I}


/-- Size of each window in the actual schedule for the printed data size. -/
def widths := SourceSizes (2^20) (6/5)

theorem scale : (0.001953:ℝ) < Real.sin (2*sample) ∧
    Real.sin (2*sample) < 0.001954 := by
  have hp : 0 ≤ 2*sample := by linarith [sample_angle.1]
  have hu : (2*sample)^3 ≤ (0.002:ℝ)^3 :=
    pow_le_pow_left₀ hp (by linarith [sample_angle.2]) 3
  exact ⟨by linarith [sample_angle.1,Real.sin_ge_sub_cube hp],
    by linarith [sample_angle.2,Real.sin_le hp]⟩

theorem crossing : (6/5:ℝ)^34 < 1/Real.sin (2*sample) ∧
    1/Real.sin (2*sample) < (6/5:ℝ)^35 := by
  have hp : 0 < Real.sin (2*sample) := by linarith [scale.1]
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [scale.1,scale.2]

theorem window (j : ℕ) : widths j = ⌈min ((6/5:ℝ)^j) 1024⌉₊ := by
  unfold widths SourceSizes
  rw [(search_source_schedule_laws _ (by norm_num : 0 < 2^20) (6/5) (by norm_num)).1]
  have hs : sqrt ((↑(2^20:ℕ)):ℝ) = 1024 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [hs]

/-- These are the four actual integer window lengths, starting at the
first exponent whose real width exceeds the critical threshold. -/
theorem windows : widths 35 = 591 ∧ widths 36 = 709 ∧
    widths 37 = 851 ∧ widths 38 = 1021 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [window,Nat.ceil_eq_iff (by decide)] <;>
    norm_num [min_def]

omit [DecidableEq I] in
theorem density (hn : Fintype.card I = 2^20) (ha : A.card = 1) :
    Real.sin sample ^ 2 = (A.card:ℝ) / Fintype.card I := by
  rw [hn,ha,sample_sine]
  norm_num

theorem failed (hn : Fintype.card I = 2^20) (ha : A.card = 1)
    (m : ℕ) (hm : 0 < m) :
    CheckedFailure A m = 1/2 + Real.sin (4*m*sample)/(4*m*Real.sin (2*sample)) ∧
      MeanQueries I m = ((m:ℝ)-1)/2 := by
  have hn' : 0 < Fintype.card I := by rw [hn]; norm_num
  have h := search_checked_random_attempt hn' A m hm
  obtain ⟨he,hq,_⟩ := search_randomized_angle hn' A sample (density hn ha)
    (by linarith [scale.1]) m hm
  refine ⟨?_,hq⟩
  rw [h.2.1,h.1,he]
  ring

/-- The critical stage has positive probability of being reached.
In every earlier window failure has probability at least one half. -/
theorem reached (hn : Fintype.card I = 2^20) (ha : A.card = 1) :
    0 < RetryReach A widths 35 := by
  unfold RetryReach
  refine Finset.prod_pos fun i hi => ?_
  have hp : 0 < widths i :=
    (search_source_schedule_laws _ (by norm_num : 0 < 2^20) (6/5) (by norm_num)).2.1 i
  have hu : widths i ≤ 493 := by
    rw [window,Nat.ceil_le]
    apply le_trans (min_le_left _ _)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5)
      (show i ≤ 34 from Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
        (by norm_num)
  have hw : (widths i:ℝ) ≤ 493 := by exact_mod_cast hu
  have hl : 0 < sample := by linarith [sample_angle.1]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (x := 4*(widths i:ℝ)*sample) (by positivity)
    (by nlinarith [sample_angle.2,Real.pi_gt_three])
  rw [(failed hn ha _ hp).1]
  have hz : 0 < Real.sin (2*sample) := by linarith [scale.1]
  positivity

end Qatlib.Papers.QSearchBoyer98.MainResults.Critical
