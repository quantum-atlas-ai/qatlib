/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.BoundedSearch

@[expose] public section

/-!
# The stated solution-count interval and the boundary schedule

The useful round in [HoyerMoscaDeWolf2003, p. 7] is A at index
k+1 for k completed improvements. The density hypotheses below are
the paper's two interval endpoints without rounding the powers of nine.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- For every positive paper index m = k+1, the interval
n/9^(m+1) ≤ t ≤ n/9^m implies the advertised 0.04 lower bound on
the true amplitude and 0.0016 on the probability of a measured solution. -/
theorem interval_success (h : V.Reliable x f) (i₀ : I) (k : ℕ)
    (hl : (Fintype.card I : ℝ) / 9 ^ (k+2) ≤ count f)
    (hu : (count f : ℝ) ≤ Fintype.card I / 9 ^ (k+1)) :
    1 / 25 ≤ Real.sqrt (good V x f i₀ k) ∧
    1 / 625 ≤ (round V i₀ k).prob x (fun z => f z.1) := by
  have : Nonempty I := ⟨i₀⟩
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlo : 1 / 81 ≤ 9 ^ k * fraction f := by
    rw [fraction, ← mul_div_assoc, le_div_iff₀ hn]
    rw [div_le_iff₀ (by positivity), pow_add] at hl
    linarith
  have hup : 9 ^ k * fraction f ≤ 1 / 9 := by
    rw [fraction, ← mul_div_assoc, div_le_iff₀ hn]
    rw [le_div_iff₀ (by positivity), pow_succ] at hu
    linarith
  have hb := marked_at_scale h i₀ hlo (Or.inr hup)
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),
    (show (1 / 625 : ℝ) ≤ good V x f i₀ k by linarith).trans
      ((round V i₀ k).flagged_le x f)⟩

/-- For high density the initial query already meets the success target.
This supplies the first branch without requiring an undefined A₀. -/
theorem initial_success (h : V.Reliable x f) (i₀ : I) (ht : 1 / 9 ≤ fraction f) :
    1 / 10 ≤ good V x f i₀ 0 := by
  linarith [(initial_bounds h i₀).1]

/-- At size one the unguarded count of rounds is zero. The complete
schedule still executes the initial circuit and all its verifications. -/
theorem singleton_schedule (V : Verifier X I W) (i₀ : I) (h : Fintype.card I = 1) :
    Nat.clog 9 (Fintype.card I) = 0 ∧
    (search V i₀).calls = 1000 * (1 + samples 20) := by
  rw [search, stage, schedule_calls, h]
  simp only [lastRound, Nat.clog_one_right, Nat.zero_sub, Nat.zero_add, sum_range_one,
    (round_recurrence V i₀).1, true_and]
  rfl

end Qatlib.Papers.BndErrSearch03.MainResults.Search
