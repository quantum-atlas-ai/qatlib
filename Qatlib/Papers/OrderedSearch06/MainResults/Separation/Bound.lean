/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A necessary inequality for any finite family of dual samples
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm
open Finset

variable {n k D : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- Reflection permutes the nonconstant frequencies, also for even
length where the central frequency is fixed. -/
theorem reverse_modes (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Ico 1 n, f (n-j) = ∑ j ∈ Ico 1 n, f j := by
  refine sum_bij' (fun j _ => n-j) (fun j _ => n-j) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hj => mirror hj
  · exact fun _ hj => mirror hj
  · exact fun _ hj => Nat.sub_sub_self (mem_Ico.mp hj).2.le
  · exact fun _ hj => Nat.sub_sub_self (mem_Ico.mp hj).2.le
  · exact fun _ _ => rfl

/-- The paired errors cost at most `2n³e` in total. -/
theorem upper [NeZero n] (h : SolvesPaperSDP n k A) (hk : k = 3 ∨ k = 4)
    {a b c : ℕ → ℝ} {e : ℝ} (he : 0 ≤ e) (hr : Residual n k a b c e) :
    ∑ j ∈ Ico 1 n, remainder A a b c j ≤ 2 * (n:ℝ)^3 * e := by
  have hu := sum_upper (by positivity) (fun j hj => pair_bound h hk he hr (j := j) hj)
  rw [sum_add_distrib,reverse_modes] at hu
  linarith only [hu]

/-- Test the fixed first-step bias using integer operations only. -/
def biasSum (n : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Ico 1 n, ((n:ℤ) - 2*j) * a j

/-- Scale the real bias term back to the exact integer numerator. -/
theorem bias_eq (n : ℕ) [NeZero n] (a : ℕ → ℤ) :
    (n:ℝ) * (∑ j ∈ Ico 1 n, slope n j * a j) = biasSum n a := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [biasSum,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  rw [slope,← mul_assoc,mul_div_cancel₀ _ hn]

/-- If a solution exists, the fixed bias, total mass, moment tolerance
and rounding allowance must satisfy this integer inequality. -/
theorem necessary [NeZero n] (h : SolvesPaperSDP n k A) (hk : k = 3 ∨ k = 4)
    (hd : 0 < D) {r s u : Samples} (ha : valid D r) (hb : valid D s) (hc : valid D u)
    {e : ℕ} (hr : Residual n k (fun j => moment D j r) (fun j => moment D j s)
      (fun j => moment D j u) e) :
    let w := mass r + mass s + mass u
    0 ≤ (n:ℤ) * D * w + biasSum n (fun j => moment D j r) +
      2 * (n:ℤ)^4 * e + 2 * (n:ℤ)^6 * w := by
  have h₁ := allowed h 1 (by omega) hd ha
  have h₂ := allowed h 2 (by omega) hd hb
  have h₃ := allowed h 3 (by omega) hd hc
  have hx := upper h hk (by positivity) hr
  simp only [remainder,sum_sub_distrib,sum_add_distrib] at hx
  unfold evaluate at h₁ h₂ h₃
  have hp : (0:ℝ) ≤ n := by positivity
  have he := bias_eq n (fun j => moment D j r)
  dsimp only at he ⊢
  apply (Int.cast_nonneg_iff (R := ℝ)).mp
  push_cast
  linarith only [he,mul_le_mul_of_nonneg_left hx hp,
    mul_nonneg hp h₁,mul_nonneg hp h₂,mul_nonneg hp h₃]

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
