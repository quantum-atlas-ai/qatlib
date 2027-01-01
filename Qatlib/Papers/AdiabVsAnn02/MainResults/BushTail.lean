/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Escape from the off-root branch

In Section 6 the annealing process is considered after its distribution
has concentrated on root zero. The leaf bits there are uniform. The two
ways to escape are a root flip and reaching an atypically large weight.
Both are charged for every possible trial.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush

open Finset
open scoped Classical
variable {n : ℕ}

/-- Exponential test for the uniform upper tail. -/
def test (z : Bits n) :=
  (((4/3:ℝ)^3)⁻¹)^n * ((4/3:ℝ)^4)^hammingWeight z

/-- The test covers the full interval starting at three quarters. -/
theorem test_covers {z : Bits n} (hz : 3*n ≤ 4*hammingWeight z) : 1 ≤ test z := by
  rw [test,inv_pow,← div_eq_inv_mul,one_le_div (by positivity),← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) hz

/-- Exact value of the exponential test in the off-root distribution. -/
theorem test_mean (n : ℕ) :
    avg (fair n) test = (337/384:ℝ)^n := by
  unfold test
  rw [avg_scale,generating]
  simp only [fair,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  norm_num

/-- Below the high-weight region, the energy increase n−w−1
exponentially suppresses every proposed root flip. -/
theorem root_uphill {b : Bath} (hb : b.rate ≤ 1/2) (z : Bits n)
    (hz : 4*hammingWeight z < 3*n) :
    b.accept (energy (true,z) - energy (false,z)) ≤ 2 * (9/10:ℝ)^n := by
  let w := hammingWeight z
  change 4*w < 3*n at hz
  have he : energy (true,z) - energy (false,z) = ((n-w-1:ℕ):ℝ) := by
    change bushCost n true w - bushCost n false w = _
    rw [bushCost_true,bushCost_false,Nat.cast_sub (by omega : 1 ≤ n-w),
      Nat.cast_sub (by omega : w ≤ n),Nat.cast_one]
  rw [he,Bath.up]
  refine (pow_le_pow_left₀ b.rate_bounds.1 hb _).trans ?_
  have h₁ : (1/2:ℝ)^(n-w) ≤ (9/10:ℝ)^n := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ (9/10:ℝ)^4) (n-w)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₂ : (1/2:ℝ)^(n-w-1) * (1/2) = (1/2:ℝ)^(n-w) := by
    rw [← pow_succ,show n-w-1+1 = n-w by omega]
  linarith

/-- The sum of the two per-proposal allowances. -/
def risk (n : ℕ) := (337/384:ℝ)^n + 2 * (9/10:ℝ)^n

private theorem root_step (l : List (Trial n)) (b : Bath) (hb : b.rate ≤ 1/2) (z : Bits n) :
    success (⟨none,b⟩::l) false z ≤ test z + (success l false z + 2*(9/10:ℝ)^n) := by
  have ht := success_bounds l true z
  have hf := success_bounds l false z
  rcases le_or_gt (3*n) (4*hammingWeight z) with h|h
  · exact (success_bounds _ _ _).2.trans (le_add_of_le_of_nonneg (test_covers h)
      (add_nonneg hf.1 (by positivity)))
  have hg : ¬goal (false,z) := by simp [goal]
  let a := b.accept (energy (true,z) - energy (false,z))
  have ha : 0 ≤ a := (b.bounds _).1
  have h₁ : a * success l true z ≤ 2*(9/10:ℝ)^n :=
    (mul_le_of_le_one_right ha ht.2).trans (root_uphill hb z h)
  have h₂ := mul_le_of_le_one_left hf.1 (sub_le_self (1:ℝ) ha)
  have h₃ : 0 ≤ test z := by unfold test; positivity
  rw [success,hit,ite_eq_right hg]
  change a * success l true z + (1-a) * success l false z ≤ _
  linarith

/-- From root zero and uniform leaves the chance of ever reaching
the optimum is exponentially small for every polynomial number of
proposals, including repeated trials at just the root. -/
theorem from_off (l : List (Trial n)) (hl : ∀ c ∈ l, c.bath.rate ≤ 1/2) :
    avg (fair n) (success l false) ≤ l.length * risk n := by
  induction l with
  | nil => simp [avg,success,hit,goal]
  | cons c l ih =>
    have hc := hl c (List.mem_cons_self ..)
    have hr := ih (fun d hd => hl _ (List.mem_cons_of_mem _ hd))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rcases c with ⟨i,b⟩
    cases i
    · have hu := avg_mono (fair_bounds n) (root_step l b hc)
      have hs (f g : Bits n → ℝ) : avg (fair n) (fun z => f z + g z) =
          avg (fair n) f + avg (fair n) g := by simp only [avg,mul_add,sum_add_distrib]
      rw [hs,test_mean,avg_add] at hu
      unfold risk at *
      linarith
    · rw [leaf_uniform]
      exact hr.trans (le_add_of_nonneg_right (by unfold risk; positivity))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Bush
