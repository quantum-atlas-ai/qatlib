/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.FirstHit

@[expose] public section

/-!
# A thousand independent executions

The repetition count from [HoyerMoscaDeWolf2003, p. 7] suffices for
a sixteenth miss bound. Separation of the generic tensor-product law
from the numerical estimate avoids expanding the product register.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

namespace Experiment

variable (P : Experiment V (Option I))

/-- One fresh execution followed by r further independent executions. -/
def further : ℕ → Experiment V (Option I)
  | 0 => P
  | r+1 => P.append (further r)

/-- The repeated circuit pays for all r+1 runs. -/
theorem further_calls (r : ℕ) : (P.further r).calls = (r + 1) * P.calls := by
  induction r with
  | zero => simp [further]
  | succ r ih => rw [further, append_calls, ih, Nat.succ_mul (r+1), Nat.add_comm]

/-- The empty response requires every independent trial to miss. -/
theorem further_miss (x : X) (r : ℕ) : (P.further r).miss x = P.miss x ^ (r + 1) := by
  induction r with
  | zero => simp [further]
  | succ r ih => rw [further, append_miss, ih, pow_succ' _ (r+1)]

/-- The probability of a false answer is at most the sum of the individual risks. -/
theorem further_wrong (x : X) (f : I → Bool) (r : ℕ) :
    (P.further r).wrong x f ≤ ((r : ℝ) + 1) * P.wrong x f := by
  induction r with
  | zero => simp [further]
  | succ r ih =>
    rw [further]
    refine (P.append_wrong _ _ _).trans ?_
    push_cast
    linarith

/-- A batch of exactly one thousand runs with the earliest answer read out. -/
def thousand : Experiment V (Option I) := P.further 999

/-- Query cost of a batch, including trials after an earlier acceptance. -/
theorem thousand_calls : P.thousand.calls = 1000 * P.calls := P.further_calls 999

/-- Risk of accepting an unmarked address anywhere in the batch. -/
theorem thousand_wrong (x : X) (f : I → Bool) :
    P.thousand.wrong x f ≤ 1000 * P.wrong x f := by
  unfold thousand
  simpa only [Nat.cast_ofNat, show (999 : ℝ) + 1 = 1000 by norm_num] using
    P.further_wrong x f 999

private theorem miss_power : (199 / 200 : ℝ) ^ 1000 ≤ 1 / 16 := by
  have hb : (2 : ℝ) ≤ (1 + 1 / 199) ^ 250 := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/199) 250)
    norm_num
  have hi : (199 / 200 : ℝ) ^ 250 ≤ 1 / 2 := by
    rw [show (199 / 200 : ℝ) = (1 + 1 / 199)⁻¹ by norm_num, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  rw [show 1000 = 250 * 4 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hi 4).trans ?_
  norm_num

/-- The miss probability drops below a sixteenth for the paper's batch size. -/
theorem thousand_miss (x : X) (h : P.miss x ≤ 199 / 200) :
    P.thousand.miss x ≤ 1 / 16 := by
  rw [thousand, further_miss]
  have hp : 0 ≤ P.miss x := P.nonneg _ Option.isNone
  exact (pow_le_pow_left₀ hp h _).trans miss_power

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
