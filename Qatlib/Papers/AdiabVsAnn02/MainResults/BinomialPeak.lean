/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bounding a binomial layer at its own empirical frequency

For Eqs. (29) and (38) of arXiv:quant-ph/0201031v1 a layer of weight w
has multiplicity n choose w. A finite calculation bounds its normalized
mass at Bernoulli parameter w/n between 1/(n+1) and one.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity

open Finset

variable {n w : ℕ}

/-- Binomial mass with the common denominator n^n removed. -/
def scaled (n w k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * (w:ℝ)^k * ((n:ℝ)-w)^(n-k)

private theorem adjacent {k : ℕ} (hk : k < n) (w : ℕ) :
    ((k:ℝ)+1)*((n:ℝ)-w)*scaled n w (k+1) =
      (w:ℝ)*((n:ℝ)-k)*scaled n w k := by
  have hc := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq n k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk.le] at hc
  have he : ((n:ℝ)-w)^(n-k) = ((n:ℝ)-w)^(n-(k+1)) * ((n:ℝ)-w) := by
    rw [← pow_succ,show n-(k+1)+1=n-k by omega]
  unfold scaled
  rw [he,pow_succ (w:ℝ) k]
  calc
    _ = ((Nat.choose n (k+1):ℝ) * (k+1:ℝ)) *
      ((w:ℝ)^(k+1) * ((n:ℝ)-w)^(n-k)) := by rw [he,pow_succ (w:ℝ) k]; ring
    _ = _ := by rw [hc,he,pow_succ (w:ℝ) k]; ring

private theorem increasing (hw : w < n) {k : ℕ} (hk : k < w) :
    scaled n w k ≤ scaled n w (k+1) := by
  have hw' : (w:ℝ) < n := by exact_mod_cast hw
  have hk' : (k:ℝ)+1 ≤ w := by exact_mod_cast Nat.succ_le_of_lt hk
  have hp : 0 < (n:ℝ)-w := sub_pos.mpr hw'
  have hb : ((k:ℝ)+1)*((n:ℝ)-w) ≤ (w:ℝ)*((n:ℝ)-k) :=
    mul_le_mul hk' (by linarith) hp.le (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)*((n:ℝ)-w))
  rw [adjacent (hk.trans hw)]
  exact mul_le_mul_of_nonneg_right hb (by unfold scaled; positivity)

private theorem decreasing (hw : w < n) {k : ℕ} (hl : w ≤ k) (hk : k < n) :
    scaled n w (k+1) ≤ scaled n w k := by
  have hw' : (w:ℝ) < n := by exact_mod_cast hw
  have hk' : (k:ℝ) < n := by exact_mod_cast hk
  have hl' : (w:ℝ) ≤ k := by exact_mod_cast hl
  have hp : 0 < (n:ℝ)-w := sub_pos.mpr hw'
  have hb : (w:ℝ)*((n:ℝ)-k) ≤ ((k:ℝ)+1)*((n:ℝ)-w) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)*((n:ℝ)-w))
  rw [adjacent hk]
  exact mul_le_mul_of_nonneg_right hb (by unfold scaled; positivity)

/-- The mass at the empirical count dominates every layer. -/
theorem peak (hw : w < n) {k : ℕ} (hk : k ≤ n) : scaled n w k ≤ scaled n w w := by
  rcases le_total k w with h|h
  · have hu (j : ℕ) (hj : k ≤ j) : j ≤ w → scaled n w k ≤ scaled n w j := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro hj
        exact (ih (by omega)).trans (increasing hw hj)
    exact hu w h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      exact (decreasing hw h hk).trans (ih (by omega))

private theorem scaled_sum (n w : ℕ) :
    ∑ k ∈ range (n+1), scaled n w k = (n:ℝ)^n := by
  calc
    _ = ((w:ℝ) + ((n:ℝ)-w))^n := by
      rw [add_pow]
      exact sum_congr rfl fun k _ => by unfold scaled; ring
    _ = _ := by rw [add_sub_cancel]

/-- The exact common denominator is between the largest numerator and
(n+1) copies of that numerator. -/
theorem scaled_bounds (hw : w < n) :
    scaled n w w ≤ (n:ℝ)^n ∧ (n:ℝ)^n ≤ ((n:ℝ)+1) * scaled n w w := by
  rw [← scaled_sum n w]
  have hp : 0 < (n:ℝ)-w := sub_pos.mpr (by exact_mod_cast hw)
  constructor
  · exact single_le_sum (f := scaled n w) (fun k _ => by unfold scaled; positivity)
      (mem_range.mpr (by omega))
  · refine (sum_le_sum fun k h => peak hw (show k ≤ n by
      have he := mem_range.mp h
      omega)).trans_eq ?_
    simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity
