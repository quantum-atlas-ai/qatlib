/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Interpolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The quantitative coefficient in the energy lower bound

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Piecewise definition of the limiting curve. -/
theorem tent_eq (s : ℝ) : tent s = if s ≤ 1/2 then s/2 else (1-s)/2 := by
  unfold tent
  split
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

/-- Writing the tent with the factor one half outside the minimum. -/
theorem tent_half (s : ℝ) : tent s = min s (1-s)/2 := by
  by_cases h : s ≤ 1-s
  · rw [tent,min_eq_left (by linarith : s/2 ≤ (1-s)/2),min_eq_left h]
  · rw [tent,min_eq_right (by linarith : (1-s)/2 ≤ s/2),min_eq_right (by linarith)]

/-- Deterministic implication behind the uniform event of Theorem 1. -/
theorem from_point (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (h : (1-(1/2+r))/2*(n-n*r) ≤ energy π (1/2+r)) (hs : s ∈ Icc (0:ℝ) 1) :
    tent s * (1-5*r) ≤ energy π s / n := by
  let b := min s (1-s)
  have hb : 0 ≤ b := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < 1/2+r := by linarith
  rw [tent_half,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ ht
  refine le_trans ?_ (transfer_lower π (by linarith : 1/2 ≤ 1/2+r) hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hb)
  change (1/2+r)*(b/2*(1-5*r)*n) ≤ b*((1-(1/2+r))/2*(n-n*r))
  linarith [mul_nonneg (mul_nonneg hb hp.le) (sq_nonneg r)]

/-- The coefficient is exactly the negative fourth root used in the paper. -/
def fraction (n : ℕ) := (n:ℝ)^(-(1/4:ℝ))

/-- The comparison point just above one half. -/
def critical (n : ℕ) := 1/2+fraction n

/-- The single-point event of Lemma 3. -/
def highPoint (π : Equiv.Perm (Bits n)) :=
  (1-critical n)/2*(n-(n:ℝ)^(3/4:ℝ)) ≤ energy π (critical n)

/-- The event is expressed with one permutation for the whole path. -/
def lowerPath (π : Equiv.Perm (Bits n)) :=
  ∀ s ∈ Icc (0:ℝ) 1, tent s*(1-5*fraction n) ≤ energy π s/n

/-- Convert the single-point power n^(3/4) to the relative error. -/
theorem fourth_identity (hn : 0 < n) :
    (n:ℝ)*fraction n = (n:ℝ)^(3/4:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold fraction
  conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hp]
  norm_num

/-- Every successful single-point test gives the full lower event. -/
theorem path_of_point (hn : 0 < n) (h : highPoint π) : lowerPath π := by
  intro s hs
  apply from_point hn (show 0 ≤ fraction n by unfold fraction; positivity) _ hs
  rw [fourth_identity hn]
  exact h

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
