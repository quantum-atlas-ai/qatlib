/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Adaptive
public import Qatlib.Papers.BndErrSearch03.MainResults.ExitLaw

@[expose] public section

/-!
# Expected checker cost at the first hit

The positive-count algorithm in [HoyerMoscaDeWolf2003, p. 7] is
charged the entire cumulative cost on each stopping branch. The
stage budgets grow geometrically by a factor of three. Beyond the useful
scale the first-hit cost series has a geometric majorant of ratio 3/16.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

variable (V : Verifier X I W) (i₀ : I)

/-- The deterministic cost of all stages through s, including stage s itself. -/
theorem cumulative_calls (s : ℕ) :
    (((adaptive V i₀).truncate (s+1)).calls : ℝ) ≤ (3 / 2 * budget) * 3 ^ s := by
  rw [Policy.truncate_calls]
  push_cast
  refine (sum_le_sum fun j _ => stage_calls V i₀ j).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (SearchRepetitionCost.geom_sum_three_le _) budget_pos.le).trans_eq ?_
  rw [pow_succ]
  ring

/-- Every payment term is nonnegative. -/
theorem payment_nonneg (x : X) (s : ℕ) : 0 ≤ (adaptive V i₀).payment x s :=
  mul_nonneg ((adaptive V i₀).hit_nonneg x (fun _ => true) s) (Nat.cast_nonneg _)

/-- Bound on the expected payment from stops strictly before scale m. -/
theorem early_payments (x : X) (m : ℕ) :
    ∑ j ∈ range m, (adaptive V i₀).payment x j ≤ (3 / 2 * budget) * (3 ^ m / 2) := by
  let A := adaptive V i₀
  have h (j : ℕ) : A.payment x j ≤ (3 / 2 * budget) * 3 ^ j :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) ((A.exits_le x j).trans
      (A.reach_bounds x j).2)).trans (cumulative_calls V i₀ j)
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (SearchRepetitionCost.geom_sum_three_le _)
    (mul_nonneg (by norm_num) budget_pos.le)

variable {V} (h : V.Reliable x f) (ht : 0 < count f)

include h ht

/-- The tail of the payment series is summable even though the per-stage
budget is unbounded. -/
theorem late_payments (j : ℕ) :
    let m := target (Fintype.card I) (count f)
    (adaptive V i₀).payment x (j+m) ≤ (3 / 2 * budget * 3 ^ m) * (3 / 16) ^ j := by
  let m := target (Fintype.card I) (count f)
  let A := adaptive V i₀
  have he := (A.exits_le x (j+m)).trans (adaptive_tail h i₀ ht j)
  refine (mul_le_mul he (cumulative_calls V i₀ (j+m)) (Nat.cast_nonneg _)
    (by positivity)).trans_eq ?_
  dsimp only [m]
  rw [pow_add]
  rw [show (3 / 16 : ℝ) = 1 / 16 * 3 by norm_num, mul_pow]
  ring

/-- The expected number of calls is finite and bounded by a constant
times √(n/t), with t used only to split the analysis into two sums. -/
theorem adaptive_expected :
    Summable ((adaptive V i₀).payment x) ∧
    (adaptive V i₀).expected x ≤ 3 * budget *
      Real.sqrt ((Fintype.card I : ℝ) / count f) := by
  let m := target (Fintype.card I) (count f)
  let A := adaptive V i₀
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/16)
    (by norm_num)).mul_left (3 / 2 * budget * 3 ^ m)
  have hs : Summable (fun j => A.payment x (j+m)) :=
    Summable.of_nonneg_of_le (fun _ => payment_nonneg V i₀ x _) (late_payments i₀ h ht) hg.summable
  have hp : Summable (A.payment x) := (summable_nat_add_iff m).mp hs
  refine ⟨hp, ?_⟩
  have hb := hs.tsum_le_tsum (late_payments i₀ h ht) hg.summable
  rw [hg.tsum_eq] at hb
  change (∑' s, A.payment x s) ≤ _
  rw [← hp.sum_add_tsum_nat_add m]
  refine (add_le_add (early_payments V i₀ x m) hb).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (target_sqrt ht (count_le f))
    (show (0:ℝ) ≤ 3 * budget from mul_nonneg (by norm_num) budget_pos.le))
  change _ ≤ 3 * budget * 3 ^ m
  linarith [mul_nonneg budget_pos.le (show (0:ℝ) ≤ 3 ^ m by positivity)]

/-- For a positive, unknown number of marked addresses the same sequence
of circuits gives a normalized first-hit distribution, returns a marked
index with probability at least 255/256 and has finite expected cost
at most 960000 √(n/t). No exact label oracle is available to the policy. -/
theorem unknown_count_search :
    let A := adaptive V i₀
    HasSum (A.atom x) 1 ∧ 255 / 256 ≤ (∑' s, A.hit x f s) ∧
      Summable (A.payment x) ∧
      A.expected x ≤ 3 * budget * Real.sqrt ((Fintype.card I : ℝ) / count f) :=
  ⟨(adaptive V i₀).atom_law x (adaptive_terminates h i₀ ht),
    adaptive_success h i₀ ht, adaptive_expected i₀ h ht⟩

end Qatlib.Papers.BndErrSearch03.MainResults.Search
