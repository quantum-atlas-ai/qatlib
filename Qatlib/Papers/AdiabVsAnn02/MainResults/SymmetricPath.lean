/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# First passage for the symmetric cost

The argument for Section 4 of arXiv:quant-ph/0201031v1 bounds the chance
of entering the entire low-weight region. It applies to arbitrary bath
sequences, with a fresh uniform bit at each step. A finite difference
condition suffices for the same proof on more general costs.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing

open Finset
open scoped Classical

variable {n : ℕ} {H : ℕ → ℝ} {z : Bits n} {f : Bits n → ℝ} {c : ℝ}

private theorem flip_tilt (z : Bits n) (i : Fin n) :
    tilt n (hammingWeight (flip i z)) ≤ 8/7 * tilt n (hammingWeight z) := by
  have h := flip_weight i z
  cases hi : z i with
  | false =>
    simp [hi,bitToNat] at h
    rw [h,tilt,tilt,pow_succ]
    linarith [show 0 ≤ (17/16:ℝ)^n * (7/8:ℝ)^hammingWeight z by positivity]
  | true =>
    simp [hi,bitToNat] at h
    rw [← h,tilt,tilt,pow_succ]
    exact le_of_eq (by ring)

private theorem proposal_bound (H : ℕ → ℝ) (b : Bath) (i : Fin n)
    (hf : ∀ y, f y ≤ tilt n (hammingWeight y) + c) :
    propose (fun y => H (hammingWeight y)) b z (flip i z) f ≤
      8/7 * tilt n (hammingWeight z) + c := by
  apply propose_le
  · exact (hf z).trans (by linarith [tilt_pos n (hammingWeight z)])
  · exact (hf _).trans (add_le_add_left (flip_tilt z i) _)

private theorem band_proposal (b : Bath) (i : Fin n) (hH : Rightward n H)
    (lo : 3*n < 7*hammingWeight z) (hi : 15*hammingWeight z < 7*n)
    (hf : ∀ y, f y ≤ tilt n (hammingWeight y) + c) :
    propose (fun y => H (hammingWeight y)) b z (flip i z) f ≤
      7/8 * tilt n (hammingWeight z) + c +
      bitToNat (z i) * (15/56 * tilt n (hammingWeight z)) := by
  cases h : z i with
  | true =>
    have hp := proposal_bound (z := z) H b i hf
    norm_num [bitToNat]
    linarith
  | false =>
    have hw := flip_weight i z
    simp [h, bitToNat] at hw
    have hd : H (hammingWeight (flip i z)) ≤ H (hammingWeight z) :=
      by rw [hw]; exact hH _ lo hi
    rw [propose_down (H := fun y => H (hammingWeight y)) b f hd]
    apply (hf _).trans
    rw [hw]
    norm_num [tilt,bitToNat,pow_succ]
    exact le_of_eq (by ring)

/-- Uniform bit choice makes the tilt a supermartingale inside the drift
interval. The finite coefficient 15/56 is the difference of the two
possible multiplicative changes. -/
theorem band_step (hn : 0 < n) (b : Bath) (hH : Rightward n H)
    (lo : 3*n < 7*hammingWeight z) (hi : 15*hammingWeight z < 7*n)
    (hf : ∀ y, f y ≤ tilt n (hammingWeight y) + c) :
    uniformStep H b f z ≤ tilt n (hammingWeight z) + c := by
  unfold uniformStep
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  refine (sum_le_sum (fun i _ => band_proposal b i hH lo hi hf)).trans ?_
  have hw : (∑ i, (bitToNat (z i) : ℝ)) = hammingWeight z := by simp [hammingWeight]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,hw]
  have h : (15:ℝ)*hammingWeight z < 7*n := by exact_mod_cast hi
  linarith [mul_lt_mul_of_pos_right h (tilt_pos n (hammingWeight z))]

private theorem high_step (hn : 0 < n) (b : Bath) (H : ℕ → ℝ)
    (hi : 7*n ≤ 15*hammingWeight z)
    (hf : ∀ y, f y ≤ tilt n (hammingWeight y) + c) :
    uniformStep H b f z ≤ c + 2 * (999/1000:ℝ)^n := by
  unfold uniformStep
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  have hu : 8/7 * tilt n (hammingWeight z) + c ≤ c + 2 * (999/1000:ℝ)^n := by
    linarith [tilt_high hi,tilt_pos n (hammingWeight z)]
  refine (sum_le_sum fun i _ => (proposal_bound (z := z) H b i hf).trans hu).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

/-- The low region includes the minimizing all-zero string. -/
def low (z : Bits n) : Prop := 7 * hammingWeight z ≤ 3*n

/-- The full continuation at any starting string is bounded by its
tilt and one exponentially small allowance for each update. -/
theorem conditional (hn : 0 < n) (hH : Rightward n H) (l : List Bath) (z : Bits n) :
    hit (uniformStep H) low l z ≤
      tilt n (hammingWeight z) + l.length * (2 * (999/1000:ℝ)^n) := by
  induction l generalizing z with
  | nil =>
    rw [hit]
    split
    · simpa using tilt_low (show 7*hammingWeight z ≤ 3*n from ‹low z›)
    · exact le_add_of_le_of_nonneg (tilt_pos _ _).le (by positivity)
  | cons b l ih =>
    rw [hit]
    split
    · exact le_add_of_le_of_nonneg (tilt_low ‹low z›) (by positivity)
    rename_i h
    have lo : 3*n < 7*hammingWeight z := lt_of_not_ge h
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases lt_or_ge (15*hammingWeight z) (7*n) with hi|hi
    · exact (band_step hn b hH lo hi ih).trans (by
        linarith [show 0 ≤ (999/1000:ℝ)^n by positivity])
    · exact (high_step hn b H hi ih).trans (by linarith [tilt_pos n (hammingWeight z)])

/-- From a uniform input the probability of ever entering the low region
has an explicit exponentially small bound for any polynomial step budget.
This is the finite-difference version of the general argument in Section 4. -/
theorem band_hit (hn : 0 < n) (hH : Rightward n H) (l : List Bath) :
    avg (fair n) (hit (uniformStep H) low l) ≤
      (255/256:ℝ)^n + l.length * (2 * (999/1000:ℝ)^n) := by
  refine (avg_mono (fair_bounds n) (conditional hn hH l)).trans_eq ?_
  rw [avg_add,tilt_initial]

/-- Section 4, with the actual cost in Eq. (13), the paper's uniform
bit proposals and any finite list of baths. Reaching the global minimum
requires this visit, even when the process skips equilibrium. -/
theorem symmetric_hit (hn : 0 < n) {q : ℕ} (hq : 3 ≤ q) (l : List Bath) :
    avg (fair n) (hit (uniformStep (cost13 q n)) low l) ≤
      (255/256:ℝ)^n + l.length * (2 * (999/1000:ℝ)^n) :=
  band_hit hn (cost_rightward hq n) l

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing
