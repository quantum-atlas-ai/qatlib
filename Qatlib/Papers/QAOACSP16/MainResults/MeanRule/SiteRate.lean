/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.LowDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining the high- and low-degree contributions

Below the smoothing cutoff we use an explicit positive probability
of an isolated mask. Its dependence on k is kept separate from the
single-exponential coefficient proved for high-degree sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPFamily Dependence

/-- Uniform per-site lower bound below the smoothing threshold. -/
def low (k : ℕ) := (1/(4:ℝ)^k)*(1/2^(k+⌈threshold k ^ 2⌉₊))

/-- Coefficient valid at all degrees, for each fixed k. -/
def fixed (k : ℕ) := min (rate k) (low k / threshold k)

/-- Strict positivity at each k. -/
theorem low_pos (k : ℕ) : 0 < low k := by unfold low;positivity

/-- The all-degree coefficient is independent of the input law,
all scope sizes and the number of sites. -/
theorem fixed_pos (k : ℕ) : 0 < fixed k :=
  lt_min (rate_pos k) (div_pos (low_pos k) (threshold_pos k))

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (b : V → Bool) {k D : ℕ}
variable (ht : F.Typical)
variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
variable (hi : Function.Injective F.scope)
include ht hb hw h₂ htop hi

/-- Every positive degree below the cutoff receives the low-degree bound. -/
theorem small (hn : (atVertex F.scope j).Nonempty)
    (hs : Real.sqrt (atVertex F.scope j).card ≤ threshold k) : low k ≤ gain F j b := by
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at he
  have h : (atVertex F.scope j).card ≤ ⌈threshold k ^ 2⌉₊ :=
    Nat.cast_le.mp (he.trans (Nat.le_ceil _))
  exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.add_le_add_left h k))) (by positivity)).trans
    (local_gain F j b hb hw h₂ htop ht hi hn)

/-- Pointwise root-degree lower bound at fixed arity. -/
theorem site_bound :
    fixed k * Real.sqrt (atVertex F.scope j).card ≤ gain F j b := by
  rcases (atVertex F.scope j).eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact nonnegative F j b ht hb
  rcases le_total (threshold k) (Real.sqrt (atVertex F.scope j).card) with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (large F j b ht hb hw h₂ htop h)
  refine le_trans ?_ (small F j b ht hb hw h₂ htop hi he h)
  exact (mul_le_mul_of_nonneg_left h (fixed_pos k).le).trans
    ((le_div_iff₀ (threshold_pos k)).mp (min_le_right _ _))

/-- With a sufficiently large global degree allowance, the stronger
coefficient applies to degree divided by √D even at low-degree sites. -/
theorem incidence_rate (hd : F.BoundedDegree D) (hD : 0 < D)
    (hs : rate k * threshold k ^ 2 ≤ low k * Real.sqrt D) :
    rate k * (atVertex F.scope j).card / Real.sqrt D ≤ gain F j b := by
  rcases (atVertex F.scope j).eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,mul_zero,zero_div]
    exact nonnegative F j b ht hb
  rcases le_total (threshold k) (Real.sqrt (atVertex F.scope j).card) with h|h
  · refine le_trans ?_ (large F j b ht hb hw h₂ htop h)
    rw [div_le_iff₀ (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (rate_pos k).le
    exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hd j)))
        (Real.sqrt_nonneg _))
  refine le_trans ?_ (small F j b ht hb hw h₂ htop hi he h)
  rw [div_le_iff₀ (by positivity)]
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hq
  exact (mul_le_mul_of_nonneg_left hq (rate_pos k).le).trans hs

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
