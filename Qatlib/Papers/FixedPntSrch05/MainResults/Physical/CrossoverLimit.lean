/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CrossoverRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp location and limiting behavior of the average-cost threshold

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open Filter Topology

/-- Difference form of the positive root equation. -/
theorem deficit (n : ℕ) :
    2*(1/2 - crossover n) = crossover n ^ (2*(n+1)) * (1 - 2*crossover n^2) := by
  have he := polynomial (crossover n) (n+1)
  rw [(location n).2,Nat.mul_succ 2 (n+1),pow_add] at he
  linarith only [he]

/-- At the old crossing the longer algorithm has a strict disadvantage. -/
theorem moves_up (n : ℕ) : crossover n < crossover (n+1) := by
  have hl := (location n).1.1
  have hu := (location n).1.2
  have hs : 0 < 1 - 2*crossover n^2 := by nlinarith
  have ht : crossover n^(2*(n+1+1)) < crossover n^(2*(n+1)) := by
    rw [Nat.mul_succ 2 (n+1),pow_add]
    exact mul_lt_of_lt_one_right (by positivity) (by nlinarith)
  have hp := polynomial (crossover n) (n+1+1)
  rw [Nat.mul_succ 2 (n+1+1),pow_add] at hp
  have hn : advantage (crossover n) (n+1+1) < 0 := by
    apply neg_of_mul_neg_right _ (by linarith : 0 ≤ 1 - crossover n)
    linarith only [hp,deficit n,mul_lt_mul_of_pos_right ht hs]
  exact (worse hl.le (n+1)).mp (by unfold advantage at hn; linarith)

/-- Error less than a geometric tail, uniformly for all q=n+2. -/
theorem bracket (n : ℕ) :
    0 < 1/2 - crossover n ∧ 1/2 - crossover n ≤ (1/2:ℝ)^(2*n+3) := by
  have hl := (location n).1.1
  have hu := (location n).1.2
  have h := pow_le_pow_left₀ hl.le hu.le (2*(n+1))
  have hs := mul_le_of_le_one_right (show 0 ≤ crossover n ^ (2*(n+1)) by positivity)
    (by nlinarith : 1 - 2*crossover n^2 ≤ 1)
  refine ⟨sub_pos.mpr hu,?_⟩
  rw [show 2*n+3 = 2*(n+1)+1 by omega,pow_succ]
  linarith only [h,hs,deficit n]

/-- The crossing approaches one half strictly from below. -/
theorem tends_half : Tendsto crossover atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ) ^ (2*n+3)) atTop (𝓝 0) := by
    simp only [pow_add,pow_mul]
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)^2)
      (by norm_num) (by norm_num)).mul_const ((1/2:ℝ)^3)
  have hz := squeeze_zero (fun n => (bracket n).1.le) (fun n => (bracket n).2) ht
  simpa using hz.const_sub (1/2:ℝ)

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
