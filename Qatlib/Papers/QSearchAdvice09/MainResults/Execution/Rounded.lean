/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both constants without a rounding surcharge

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset

namespace Schedule
variable {n : ℕ} {p : ℝ}

/-- Finite integer query bound, including exact fallback and confirmation.
When p=1 only the first direct query is needed. -/
theorem by_advice (hn : 0 < n) (hp : 0 < p) (hu : p ≤ 1) :
    budget p n (fallback n) ≤ 83 / Real.sqrt p + 4 / 3 := by
  rcases hu.eq_or_lt with h|hu
  · subst p
    rw [certain]
    norm_num
  obtain ⟨j,hj,he,hq⟩ := barrier hp hu
  have hf : 0 ≤ 2 * factor + 3 := by norm_num [factor,algThreeK]
  have hc : (2 * factor + 3) * algThreeK ≤ 40 := by norm_num [factor,algThreeK]
  have hs := Real.sqrt_pos.mpr hp
  have hi : (1:ℝ) ≤ 1 / Real.sqrt p :=
    (le_div_iff₀ hs).mpr (by simpa using Real.sqrt_le_one.mpr hu.le)
  calc
    _ ≤ 2 + (2 * factor + 3) * ((1-hit p 0) * algThreeK ^ j) := by
      unfold budget
      linarith only [main_cost hp.le hu.le hj hq (rounds n),tail_cost hn hp.le hu.le hj hq]
    _ ≤ 2 + (2 * factor + 3) * (algThreeK / Real.sqrt p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left he hf)
    _ = 2 + ((2 * factor + 3) * algThreeK) / Real.sqrt p := by ring
    _ ≤ 2 + 40 / Real.sqrt p := add_le_add le_rfl (div_le_div_of_nonneg_right hc hs.le)
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at hi ⊢
      linarith

/-- Both constants in Proposition 3.2 hold with no rounding surcharge.
For a zero probability label the uniform bound remains available. -/
theorem both (hn : 0 < n) (hp : 0 < p) (hu : p ≤ 1) :
    AdviceSchedule.adviceExpectedQueries algThreeK p n (fallback n) ≤
      min (83 / Real.sqrt p + 4 / 3) (53 * Real.sqrt n) := by
  rw [← agreement]
  exact le_min (by_advice hn hp hu) (universally hn hp.le hu)

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
