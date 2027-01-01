/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.OptimalTruncation

@[expose] public section

/-!
# Two failures in the continuous rounding argument

We check the two intermediate displays of [ElgartHagedorn2012SwitchAdiab,
p. 14] directly. A real optimum can be at an integer off the admissible
lattice. The later insertion of K⁻¹ᐟ³ in each parenthesis decreases the
sum whenever K exceeds one.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Truncation

open Majorant Weights

open Finset Real

private theorem center_at_two {g x : ℝ} (hg : 0 < g) (hx : 0 < x) :
    center 2 2 g ((2 * (x * exp 1) ^ 4) ^ 3 / g ^ 2) = x := by
  rw [center, div_mul_cancel₀ _ (by positivity : g ^ 2 ≠ 0),
    ← Real.rpow_natCast_mul (by positivity), show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    Real.rpow_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← Real.rpow_natCast_mul (by positivity),
    show (↑(4 : ℕ) : ℝ) * (1 / (2 * 2)) = 1 by norm_num,
    Real.rpow_one, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- For α = 2, ρ = 2 and every positive gap there are arbitrarily high integer
centres 3m+2. No truncation order can make 3N+1 lie between the floor and
ceiling of these centres as required in the printed rounding rule. -/
theorem rounding_fails {g : ℝ} (hg : 0 < g) (m : ℕ) :
    let τ := (2 * (((↑(3 * m + 2 : ℕ) : ℝ) * exp 1) ^ 4)) ^ 3 / g ^ 2
    0 < τ ∧ center 2 2 g τ = ↑(3 * m + 2 : ℕ) ∧
      ¬ ∃ N : ℕ, ⌊center 2 2 g τ⌋₊ ≤ 3 * N + 1 ∧ 3 * N + 1 ≤ ⌈center 2 2 g τ⌉₊ := by
  let x : ℝ := ↑(3 * m + 2 : ℕ)
  have he := center_at_two hg (show 0 < x by dsimp [x]; positivity)
  dsimp only
  refine ⟨by positivity, he, ?_⟩
  rw [he]
  unfold x
  rw [Nat.floor_natCast, Nat.ceil_natCast]
  omega

/-- For every nonempty finite sum and K above one, inserting the displayed
factor K⁻¹ᐟ³ into each cubed parenthesis after (IV.3) makes the bound strictly
smaller. No runtime hypothesis reverses this inequality. -/
theorem extra_factor_decreases {K ρ g τ : ℝ} (hK : 1 < K)
    (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ) (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ range N,
      ratio α (K ^ (-(1 / 3 : ℝ)) * ρ) g τ (3 * (↑(i + 1 : ℕ) : ℝ)) ^ (i + 1)) <
      ∑ i ∈ range N, ratio α ρ g τ (3 * (↑(i + 1 : ℕ) : ℝ)) ^ (i + 1) := by
  have hK₀ : 0 < K := by linarith
  have hK₁ : K ^ (-(1 / 3 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hK (by norm_num)
  have hρ' := mul_lt_of_lt_one_left hρ hK₁
  refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun i _ => ?_
  unfold ratio
  gcongr

end Qatlib.Papers.SwitchAdiab12.MainResults.Truncation
