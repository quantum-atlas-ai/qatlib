/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.RemainderProfile

@[expose] public section

/-!
# Optimizing the remainder on the lattice of allowed orders

For the comparison in [ElgartHagedorn2012SwitchAdiab, (IV.2)] the
continuous variable x = 3N+1 ranges over 4, 7, 10, … at positive integer
orders. We compare the two consecutive admissible candidates bracketing
the continuous minimum, clipping to the first order at the left boundary.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Truncation

open Majorant Weights

open Real

/-- The minimizing real power index of the continuous relaxation in Section IV.
This expression is in x = 3N+1, with ρ standing for 2CR. -/
def center (α ρ g τ : ℝ) : ℝ :=
  ((τ * g ^ 2) ^ (1 / 3 : ℝ) / ρ) ^ (1 / (2 * α)) * Real.exp (-1)

/-- The lower admissible order next to a real power index x, clipped at order one. -/
def lowerOrder (x : ℝ) : ℕ := max 1 ⌊(x - 1) / 3⌋₊

/-- An integer minimizer of the comparison in (IV.2) among positive truncation
orders. A tie between the two adjacent candidates is resolved in favour of the lower order. -/
def optimal (α ρ g τ : ℝ) : ℕ :=
  let n := lowerOrder (center α ρ g τ)
  if comparison α ρ g τ n ≤ comparison α ρ g τ (n + 1) then n else n + 1

/-- The chosen truncation retains at least the first correction. -/
theorem optimal_pos (α ρ g τ : ℝ) : 1 ≤ optimal α ρ g τ := by
  let n := lowerOrder (center α ρ g τ)
  have hn : 1 ≤ n := le_max_left _ _
  change 1 ≤ if comparison α ρ g τ n ≤ comparison α ρ g τ (n + 1) then n else n + 1
  split <;> omega

private def profile (z x : ℝ) := x * (log x - log z - 1)

private theorem profile_min {z a b : ℝ} (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (h : (b ≤ a ∧ a ≤ z) ∨ (z ≤ a ∧ a ≤ b)) : profile z a ≤ profile z b := by
  have ht := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at ht
  have hc := mul_le_mul_of_nonneg_right ht hb.le
  rw [sub_mul _ (1 : ℝ) b, div_mul_cancel₀ _ hb.ne', one_mul] at hc
  have hs : 0 ≤ (log a - log z) * (b - a) := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (log_le_log ha h₂))
        (sub_nonpos.mpr h₁)
    · exact mul_nonneg (sub_nonneg.mpr (log_le_log hz h₁)) (sub_nonneg.mpr h₂)
  unfold profile
  linarith

variable {α ρ g τ : ℝ}

private theorem log_center (hα : 0 < α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ) :
    log (center α ρ g τ) = (log (τ * g ^ 2) - 3 * log ρ) / (6 * α) - 1 := by
  unfold center
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow (by positivity),
    Real.log_div (by positivity) hρ.ne', Real.log_rpow (by positivity)]
  field_simp
  ring

private theorem log_comparison (hα : 0 < α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (N : ℕ) :
    log (comparison α ρ g τ N) = log (ρ / g) + 2 * α *
      (log (center α ρ g τ) + 1 + profile (center α ρ g τ) (index N)) := by
  have hx := index_pos N
  unfold profile comparison ratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx, Real.log_pow, Real.log_div (show ρ ^ 3 * index N ^ (6 * α) ≠ 0 by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hx, log_center hα hρ hg hτ]
  unfold index
  push_cast
  field_simp
  ring

private theorem compare_of_between (hα : 0 < α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (n m : ℕ) (h : (index m ≤ index n ∧ index n ≤ center α ρ g τ) ∨
      (center α ρ g τ ≤ index n ∧ index n ≤ index m)) :
    comparison α ρ g τ n ≤ comparison α ρ g τ m := by
  apply (Real.log_le_log_iff (comparison_pos α hρ hg hτ n) (comparison_pos α hρ hg hτ m)).mp
  rw [log_comparison hα hρ hg hτ, log_comparison hα hρ hg hτ]
  have hz : 0 < center α ρ g τ := by unfold center; positivity
  have hi := profile_min hz (index_pos n) (index_pos m) h
  gcongr

private theorem index_mono {n m : ℕ} (h : n ≤ m) : index n ≤ index m := by
  unfold index
  gcongr

private theorem lower_le {x : ℝ} (h : 1 < lowerOrder x) : index (lowerOrder x) ≤ x := by
  unfold lowerOrder at h ⊢
  have he : 1 < ⌊(x - 1) / 3⌋₊ := by omega
  rw [max_eq_right he.le]
  unfold index
  have hs := Nat.floor_le (Nat.pos_of_floor_pos (lt_trans Nat.zero_lt_one he)).le
  linarith

private theorem upper_ge (x : ℝ) : x ≤ index (lowerOrder x + 1) := by
  have hs : (⌊(x - 1) / 3⌋₊ : ℝ) ≤ ↑(lowerOrder x) := by
    exact_mod_cast le_max_right 1 ⌊(x - 1) / 3⌋₊
  unfold index
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.lt_floor_add_one ((x - 1) / 3)]

/-- At positive exponent, radius, gap and time, the two-candidate rule minimizes
the unweighted scalar upper bound in (IV.2) over every positive integer order.
This concerns the comparison bound, with no assertion of optimal physical runtime. -/
theorem minimizes (hα : 0 < α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (m : ℕ) (hm : 1 ≤ m) :
    comparison α ρ g τ (optimal α ρ g τ) ≤ comparison α ρ g τ m := by
  let n := lowerOrder (center α ρ g τ)
  have hl : comparison α ρ g τ (optimal α ρ g τ) ≤ comparison α ρ g τ n := by
    dsimp only [optimal]
    split_ifs with h
    · exact le_rfl
    · exact (not_le.mp h).le
  have hr : comparison α ρ g τ (optimal α ρ g τ) ≤ comparison α ρ g τ (n + 1) := by
    dsimp only [optimal]
    split_ifs with h
    · exact h
    · exact le_rfl
  rcases lt_trichotomy m n with h | h | h
  · exact hl.trans (compare_of_between hα hρ hg hτ n m
      (Or.inl ⟨index_mono h.le, lower_le (hm.trans_lt h)⟩))
  · rw [h]
    exact hl
  · exact hr.trans (compare_of_between hα hρ hg hτ (n + 1) m
      (Or.inr ⟨upper_ge _, index_mono h⟩))

end Qatlib.Papers.SwitchAdiab12.MainResults.Truncation
