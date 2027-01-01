/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BitLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A temperature-independent drift interval for the symmetric annealing example

For the actual cost in Eq. (13) of arXiv:quant-ph/0201031v1 we verify
a finite difference, including the lower-order terms. The first passage
argument only needs downhill moves to the right in a short interval
strictly to the left of half weight.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing

open Finset

/-- Within this band increasing the Hamming weight is accepted at every
temperature. This is a condition on the finite cost. -/
def Rightward (n : ℕ) (H : ℕ → ℝ) : Prop :=
  ∀ w : ℕ, 3*n < 7*w → 15*w < 7*n → H (w+1) ≤ H w

/-- Exact discrete derivative of the symmetric three-bit cost. -/
theorem cost_difference (q n w : ℕ) :
    cost13 q n (w+1) - cost13 q n w =
      ((n:ℝ)-w-1) * ((q:ℝ) * ((n:ℝ)-3*w-2) / 2 + w) := by
  unfold cost13
  push_cast
  ring

/-- No barrier parameter, critical temperature or limiting derivative
is needed for the cost in Eq. (13). -/
theorem cost_rightward {q : ℕ} (hq : 3 ≤ q) (n : ℕ) : Rightward n (cost13 q n) := by
  intro w hlo hhi
  apply sub_nonpos.mp
  rw [cost_difference]
  have ht : (3:ℝ)*n < 7*w := by exact_mod_cast hlo
  have hw : (w:ℝ)+1 ≤ n := by exact_mod_cast (show w+1 ≤ n by omega)
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hb : (n:ℝ)-3*w-2 ≤ 0 := by linarith
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  linarith [mul_le_mul_of_nonpos_right hq' hb]

/-- One update proposed at a uniformly drawn bit, with the exact
Metropolis acceptance of Section 3. -/
def uniformStep {n : ℕ} (H : ℕ → ℝ) (b : Bath) (f : Bits n → ℝ) (z : Bits n) : ℝ :=
  (∑ i, propose (fun y => H (hammingWeight y)) b z (flip i z) f) / n

/-- Averaging over all n proposals preserves the probability interval. -/
theorem uniform_bounded {n : ℕ} (hn : 0 < n) (H : ℕ → ℝ) :
    Bounded (uniformStep (n := n) H) := by
  intro b f hf z
  refine ⟨div_nonneg (sum_nonneg fun _ _ => propose_nonneg _ _ _ _ (fun y => (hf y).1))
    (Nat.cast_nonneg _),?_⟩
  apply (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  exact (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ =>
    propose_le _ _ _ _ (hf _).2 (hf _).2).trans_eq (by simp)

/-- A tilted Hamming weight. The initial law has exponentially small
expectation while every visit below the band has value at least one. -/
def tilt (n w : ℕ) : ℝ := (17/16:ℝ)^n * (7/8:ℝ)^w

/-- The tilt is strictly positive even at the endpoints. -/
theorem tilt_pos (n w : ℕ) : 0 < tilt n w := by unfold tilt; positivity

/-- The tilt dominates the success indicator throughout the low-weight region. -/
theorem tilt_low {n w : ℕ} (h : 7*w ≤ 3*n) : 1 ≤ tilt n w := by
  apply (pow_le_pow_iff_left₀ zero_le_one (tilt_pos n w).le (by decide : (7:ℕ) ≠ 0)).mp
  rw [one_pow,tilt,mul_pow,← pow_mul,← pow_mul]
  have h₁ : 1 ≤ ((17/16:ℝ)^7 * (7/8:ℝ)^3)^n :=
    one_le_pow₀ (by norm_num)
  rw [mul_pow,← pow_mul,← pow_mul] at h₁
  rw [Nat.mul_comm n 7]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : w*7 ≤ 3*n)) (by positivity))

/-- Above the band the tilt is exponentially small. -/
theorem tilt_high {n w : ℕ} (h : 7*n ≤ 15*w) : tilt n w ≤ (999/1000:ℝ)^n := by
  apply (pow_le_pow_iff_left₀ (tilt_pos n w).le (by positivity) (by decide : (15:ℕ) ≠ 0)).mp
  have h₁ : ((17/16:ℝ)^15 * (7/8:ℝ)^7)^n ≤ ((999/1000:ℝ)^15)^n :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h₁
  rw [tilt,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm n 15]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 7*n ≤ w*15)) (by positivity)) h₁

/-- The exact initial expectation under the uniform distribution on strings. -/
theorem tilt_initial (n : ℕ) :
    avg (fair n) (fun z => tilt n (hammingWeight z)) = (255/256:ℝ)^n := by
  rw [show (fun z : Bits n => tilt n (hammingWeight z)) =
    fun z => (17/16:ℝ)^n * (7/8:ℝ)^hammingWeight z from rfl,
    avg_scale,generating]
  simp only [fair,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  norm_num

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing
