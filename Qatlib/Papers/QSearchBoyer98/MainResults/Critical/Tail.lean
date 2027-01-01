/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Four
public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The post-threshold estimate and the total estimate have different statuses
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


/-- Factor out the probability of reaching the first critical attempt. -/
theorem split_reach (A : Finset I) (k : ℕ) :
    RetryReach A widths (35+k) = RetryReach A widths 35 * RetryReach A tailSize k := by
  simp only [RetryReach,Finset.prod_range_add,tailSize]

/-- On the conditional run, the mean is finite and already exceeds the
proposed three-halves bound. This concerns the estimate inside the proof
of Theorem 3, separately from its big-O conclusion. -/
theorem tail_counterexample (hn : Fintype.card I = 2^20) (ha : A.card = 1) :
    0 < RetryReach A widths 35 ∧
      ∃ b : ℝ, HasSum (fun k => RetryReach A widths (35+k) *
        MeanQueries I (widths (35+k)) / RetryReach A widths 35) b ∧
        3/2 * (1/Real.sin (2*sample)) < 775 ∧ 775 < b := by
  have hp := reached hn ha
  have ht : 0 < A.card := by omega
  have hl : A.card < Fintype.card I := by rw [hn,ha]; norm_num
  obtain ⟨q,hq,_⟩ := search_source_expected_grover_iterations
    (6/5) (by norm_num) (by norm_num) A ht hl
  rw [hn] at hq
  let f (k : ℕ) := RetryReach A widths (35+k) * MeanQueries I (widths (35+k)) /
    RetryReach A widths 35
  have hs : Summable f := (hq.summable.comp_injective
    (i := fun k : ℕ => 35+k) (by intro a b he; dsimp at he; omega)).div_const _
  refine ⟨hp,_,hs.hasSum,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by linarith [scale.1])]
    linarith [scale.1]
  have hme (k : ℕ) : 0 ≤ f k := by
    have hm : ∀ k, 0 < widths k :=
      (search_source_schedule_laws _ (by norm_num : 0 < 2^20) (6/5) (by norm_num)).2.1
    have hreach := (search_retry_prefix (lt_trans ht hl) A widths hm (35+k)).1
    have hmean := (search_source_phase_mean_bound (6/5) (by norm_num) A ht hl (35+k)).1
    rw [hn] at hmean
    exact div_nonneg (mul_nonneg hreach hmean) hp.le
  refine lt_of_lt_of_le ?_ (hs.sum_le_tsum (Finset.range 4) (fun k _ => hme k))
  have he (k : ℕ) : f k = RetryReach A tailSize k * MeanQueries I (tailSize k) := by
    unfold f
    rw [split_reach,mul_assoc,mul_div_cancel_left₀ _ hp.ne']
    rfl
  simp_rw [he]
  exact four hn ha

/-- A concrete finite table. The unconditional bound survives the
failure of the conditional estimate, with the very same costs. -/
theorem separation :
    let I := Fin (2^20)
    let S : Finset I := {0}
    0 < RetryReach S widths 35 ∧
      3/2 * (1/Real.sin (2*sample)) <
        ∑' k, RetryReach S widths (35+k) * MeanQueries I (widths (35+k)) /
          RetryReach S widths 35 ∧
      (∑' k, RetryReach S widths k * MeanQueries I (widths k)) <
        9/2 * (1/Real.sin (2*sample)) := by
  let S : Finset (Fin (2^20)) := {0}
  have ha : S.card = 1 := Finset.card_singleton _
  have hn : Fintype.card (Fin (2^20)) = 2^20 := Fintype.card_fin _
  obtain ⟨hp,b,hb,hu,hl⟩ := tail_counterexample hn ha
  refine ⟨hp,?_,?_⟩
  · rw [hb.tsum_eq]
    exact hu.trans hl
  have he := mean S (by omega) (by rw [hn,ha]; norm_num)
    (by linarith [sample_angle.1] : 0 < sample)
    (by linarith [sample_angle.2,Real.pi_gt_three]) (density hn ha)
  rw [hn] at he
  exact he

end Qatlib.Papers.QSearchBoyer98.MainResults.Critical
