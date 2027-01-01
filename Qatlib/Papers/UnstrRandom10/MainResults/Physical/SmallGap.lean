/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Budget
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.BasinEvent
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential smallness of the true minimum gap

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


open scoped Topology

/-- The geometric factor dominates all fixed powers of the spin count. -/
theorem vanishing (k : ℕ) : Tendsto
    (fun n : ℕ => (n:ℝ)^k * ((2:ℝ)^(-(1/2:ℝ)))^n) atTop (𝓝 0) := by
  exact tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

/-- Vanishing probability of exceeding even the bare exponential scale. -/
theorem big_rare : Tendsto (fun n =>
    chance (fun π : Equiv.Perm (Bits n) => thin n < minGap π)) atTop (𝓝 0) := by
  have he := (vanishing 4).const_mul (144:ℝ)
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => chance_nn _) ?_ he
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (thin_tail hn).trans_eq (mul_assoc _ _ _)

/-- Theorem 2 for the full scrambled Hamiltonian. The minimizing
parameter may depend on the permutation. -/
theorem theorem_two : Tendsto (fun n =>
    chance (fun π : Equiv.Perm (Bits n) =>
      minGap π ≤ (n:ℝ)^2 * (2:ℝ)^(-(n:ℝ)/6))) atTop (𝓝 1) := by
  apply high_probability (B := fun n (π : Equiv.Perm (Bits n)) => thin n < minGap π) big_rare
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro π h
  refine (le_of_not_gt h).trans ?_
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold thin
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)

/-- A physical parameter at that scale exists with high probability. -/
theorem small_at_point : Tendsto (fun n =>
    chance (fun π : Equiv.Perm (Bits n) =>
      ∃ s ∈ Icc (0:ℝ) 1, gap π s ≤ (n:ℝ)^2 * thin n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' theorem_two tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => chance_one _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  apply chance_mono
  intro π h
  obtain ⟨s,hs,he,_⟩ := minGap_attained π
  exact ⟨s,hs,he.ge.trans h⟩

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
