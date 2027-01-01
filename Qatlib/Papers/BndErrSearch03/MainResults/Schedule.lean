/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.FreshTrials
public import Qatlib.Papers.BndErrSearch03.MainResults.Trial

@[expose] public section

/-!
# A schedule of verified search rounds

The product circuit executes the same ordered list of trials as
[HoyerMoscaDeWolf2003, p. 7]. It returns the first verified address
or no answer. Each constituent round has its own verification payment.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- Execute one batch at each scale up to k, in increasing order.
All final verifications use the precision selected by stage s. -/
def schedule (V : Verifier X I W) (i₀ : I) (s : ℕ) : ℕ → Experiment V (Option I)
  | 0 => (trial V i₀ s 0).thousand
  | k+1 => (schedule V i₀ s k).append (trial V i₀ s (k+1)).thousand

/-- Stage s covers every scale from 0 through s. -/
def stage (V : Verifier X I W) (i₀ : I) (s : ℕ) : Experiment V (Option I) :=
  schedule V i₀ s s

/-- The complete fixed-budget search uses only the size of the index space. -/
def search (V : Verifier X I W) (i₀ : I) : Experiment V (Option I) :=
  stage V i₀ (lastRound (Fintype.card I))

/-- Exact call count of the scheduled circuit. In particular the final
majority cost occurs inside the sum over rounds. -/
theorem schedule_calls (V : Verifier X I W) (i₀ : I) (s k : ℕ) :
    (schedule V i₀ s k).calls =
      1000 * ∑ j ∈ range (k+1), ((round V i₀ j).calls + samples (precision s)) := by
  induction k with
  | zero => rw [schedule, Experiment.thousand_calls, trial_calls, sum_range_one]
  | succ k ih =>
    rw [schedule, Experiment.append_calls, ih, Experiment.thousand_calls, trial_calls,
      sum_range_succ _ (k+1), ← mul_add]

variable (h : V.Reliable x f) (i₀ : I)
include h

/-- A schedule containing the useful scale has a small miss probability.
No assumption on other rounds' success rates is needed. -/
theorem schedule_miss (s k : ℕ) (ht : 0 < count f)
    (hk : target (Fintype.card I) (count f) ≤ k) :
    (schedule V i₀ s k).miss x ≤ 1 / 16 := by
  have hm := Experiment.thousand_miss _ x (trial_miss h i₀ s ht)
  induction k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hk] at hm
    rw [schedule]
    exact hm
  | succ k ih =>
    rw [schedule, Experiment.append_miss]
    rcases hk.eq_or_lt with he | hl
    · rw [he] at hm
      refine le_trans ?_ hm
      exact mul_le_of_le_one_left (Experiment.nonneg _ _ Option.isNone)
        (Experiment.le_one _ _ Option.isNone)
    refine le_trans ?_ (ih (Nat.le_of_lt_succ hl))
    exact mul_le_of_le_one_right (Experiment.nonneg _ _ Option.isNone)
      (Experiment.le_one _ _ Option.isNone)

/-- A union bound for false acceptance over every candidate of the schedule. -/
theorem schedule_wrong (s k : ℕ) :
    (schedule V i₀ s k).wrong x f ≤
      ((k : ℝ) + 1) * 1000 * tolerance (precision s) := by
  have hb (j : ℕ) : (trial V i₀ s j).thousand.wrong x f ≤ 1000 * tolerance (precision s) :=
    ((trial V i₀ s j).thousand_wrong x f).trans
      (mul_le_mul_of_nonneg_left (trial_wrong h i₀ s j) (by norm_num))
  induction k with
  | zero =>
    rw [schedule, Nat.cast_zero, zero_add, one_mul]
    exact hb _
  | succ k ih =>
    rw [schedule]
    refine (Experiment.append_wrong _ _ _ _).trans ((add_le_add ih (hb (k+1))).trans_eq ?_)
    push_cast
    ring

/-- After the useful scale, every new stage independently misses with
probability at most one sixteenth. -/
theorem stage_miss (s : ℕ) (ht : 0 < count f)
    (hs : target (Fintype.card I) (count f) ≤ s) :
    (stage V i₀ s).miss x ≤ 1 / 16 :=
  schedule_miss h i₀ s s ht hs

/-- The probability of accepting a false positive decays geometrically
in the stage number, uniformly over all solution counts. -/
theorem stage_wrong (s : ℕ) :
    (stage V i₀ s).wrong x f ≤ 1 / 512 * (1 / 2) ^ s := by
  refine (schedule_wrong h i₀ s s).trans ?_
  have hs : (s : ℝ) + 1 ≤ 2 ^ s := by
    simpa [add_comm, one_add_one_eq_two] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) s
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by norm_num : (0:ℝ) ≤ 1000)) (tolerance_bounds _).1).trans ?_
  rw [tolerance, precision, pow_add, two_mul, pow_add]
  have hcancel : (2:ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hn : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
  linarith [congrArg (fun z => z * (1 / 2 : ℝ) ^ s) hcancel]

end Qatlib.Papers.BndErrSearch03.MainResults.Search
