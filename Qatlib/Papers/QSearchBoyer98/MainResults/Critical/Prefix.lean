/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Discount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Telescoping along the true retry process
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


/-- Each prefix charges failed attempts too. The remaining reserve is
discounted by the actual probability of reaching the next attempt. -/
theorem charged_prefix (A : Finset I) (ha : 0 < A.card) (hb : A.card < Fintype.card I)
    {θ : ℝ} (hl : 0 < θ) (hu : θ < pi/2)
    (hd : Real.sin θ ^ 2 = (A.card:ℝ) / Fintype.card I)
    (n : ℕ) :
    let m := SourceSizes (Fintype.card I) (6/5)
    let s := Real.sin (2*θ)
    let w := SourceWidths (Fintype.card I) (6/5)
    (∑ k ∈ Finset.range n, RetryReach A m k * MeanQueries I (m k))*s +
      RetryReach A m n * reserve (w n*s) ≤ reserve s := by
  let m := SourceSizes (Fintype.card I) (6/5)
  let s := Real.sin (2*θ)
  let w := SourceWidths (Fintype.card I) (6/5)
  have hn := lt_trans ha hb
  have hm : ∀ k, 0 < m k := (search_source_schedule_laws _ hn (6/5) (by norm_num)).2.1
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc := (search_integer_cap _ _ ha hb θ hl hu hd).2
  dsimp only
  induction n with
  | zero => simp [SourceWidths,RetryReach]
  | succ n ih =>
    have he : RetryReach A m (n+1) = RetryReach A m n * CheckedFailure A (m n) := by
      rw [RetryReach,Finset.prod_range_succ,RetryReach]
    have hh := mul_le_mul_of_nonneg_left (round hn A hd hs hc n)
      (search_retry_prefix hn A m hm n).1
    dsimp only [m] at he
    rw [Finset.sum_range_succ,he]
    linarith only [ih,hh]

/-- The sum of reached-stage means is bounded strictly by the advertised
total coefficient times the critical width. No charge is restricted to
the successful stage. -/
theorem mean (A : Finset I) (ha : 0 < A.card) (hb : A.card < Fintype.card I)
    {θ : ℝ} (hl : 0 < θ) (hu : θ < pi/2)
    (hd : Real.sin θ ^ 2 = (A.card:ℝ) / Fintype.card I) :
    let m := SourceSizes (Fintype.card I) (6/5)
    (∑' k, RetryReach A m k * MeanQueries I (m k)) < 9/2 * (1/Real.sin (2*θ)) := by
  let m := SourceSizes (Fintype.card I) (6/5)
  let s := Real.sin (2*θ)
  have hn := lt_trans ha hb
  have hm : ∀ k, 0 < m k := (search_source_schedule_laws _ hn (6/5) (by norm_num)).2.1
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  obtain ⟨q,hq,_⟩ := search_source_expected_grover_iterations
    (6/5) (by norm_num) (by norm_num) A ha hb
  suffices h : (∑' k, RetryReach A m k * MeanQueries I (m k)) ≤ reserve s / s by
    exact h.trans_lt (by
      rw [← mul_div_assoc,mul_one]
      exact div_lt_div_of_pos_right (initial hs (Real.sin_le_one _)) hs)
  apply hq.summable.tsum_le_of_sum_range_le
  intro n
  rw [le_div_iff₀ hs]
  refine le_trans (le_add_of_nonneg_right ?_) (charged_prefix A ha hb hl hu hd n)
  exact mul_nonneg (search_retry_prefix hn A m hm n).1 (positive _).le

/-- The terminal trace law of the original algorithm satisfies the
nine-halves bound for all nonempty proper marked sets. -/
theorem total (A : Finset I) (ha : 0 < A.card) (hb : A.card < Fintype.card I) :
    let m := SourceSizes (Fintype.card I) (6/5)
    ∃ θ q : ℝ, 0 < θ ∧ θ < pi/2 ∧ Real.sin θ ^ 2 = (A.card:ℝ) / Fintype.card I ∧
      HasSum (fun x : TerminalTrace I m => TerminalMass A m x * (TerminalCost m x : ℝ)) q ∧
      0 ≤ q ∧ q < 9/2 * (1/Real.sin (2*θ)) := by
  obtain ⟨θ,hl,hu,hd,_⟩ := search_principal_angle A ha hb
  obtain ⟨q,hq,hp,he,_⟩ := search_source_terminal_cost
    (6/5) (by norm_num) (by norm_num) A ha hb
  exact ⟨θ,q,hl,hu,hd,hq,hp,he.trans_lt (mean A ha hb hl hu hd)⟩

end Qatlib.Papers.QSearchBoyer98.MainResults.Critical
