/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Bounds
public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Distribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Testing the cosine sum with rounded moments and an explicit allowance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm
open Finset

variable {n k D : ℕ} [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

omit [NeZero n] in
/-- Summing a uniform bound over the nonconstant modes costs at most
the size of the full window on the nonnegative side. -/
theorem sum_upper {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j ∈ Ico 1 n, f j ≤ C) : ∑ j ∈ Ico 1 n, f j ≤ n * C := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hc

/-- A single sample of a feasible stage can fall below zero by at most
the sum of its coefficient-weighted rounding errors. -/
theorem single_test (h : SolvesPaperSDP n k A) (t : ℕ) (ht : t ≤ k)
    (hd : 0 < D) {x : ℕ} (hx : x ≤ 2*D) :
    0 ≤ (D:ℝ) + (∑ j ∈ Ico 1 n, 2 * coeff (A t) j * sample D (abscissa D x) j) +
      2 * (n:ℝ)^5 := by
  let z := point D (abscissa D x)
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) D)
    (test_positive h t ht z (point_norm _ _))
  rw [mul_add,mul_one,Finset.mul_sum] at hp
  have he (j : ℕ) (hj : j ∈ Ico 1 n) :
      D * (2 * coeff (A t) j * (z^j).re) -
        2 * coeff (A t) j * sample D (abscissa D x) j ≤ 2 * (n:ℝ)^4 := by
    have hjn : (j:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hj).2.le
    have hl := (accuracy hd (within hx) j).trans (pow_le_pow_left₀ (by positivity) hjn 2)
    have hb := coeff_bound h t ht j
    rw [show (D:ℝ) * (2 * coeff (A t) j * (z^j).re) -
        2 * coeff (A t) j * sample D (abscissa D x) j =
        2 * coeff (A t) j * ((D:ℝ) * (z^j).re - sample D (abscissa D x) j) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm]
    have hu := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) hl
      (abs_nonneg _) (by positivity)
    convert hu using 1
    ring
  have hs := sum_upper (by positivity) he
  rw [sum_sub_distrib] at hs
  linarith only [hp,hs]

/-- Weighted integer evaluation of one row, including the constant term. -/
def evaluate (n D : ℕ) (f : ℕ → ℝ) (r : Samples) : ℝ :=
  (D:ℝ) * mass r + ∑ j ∈ Ico 1 n, 2 * f j * moment D j r

/-- A positive measure tests a feasible stage with a single total
error allowance, even if some of the weights vanish. -/
theorem allowed (h : SolvesPaperSDP n k A) (t : ℕ) (ht : t ≤ k)
    (hd : 0 < D) {r : Samples} (hv : valid D r) :
    0 ≤ evaluate n D (coeff (A t)) r + 2 * (n:ℝ)^5 * mass r := by
  induction r with
  | nil => simp [evaluate,mass,moment]
  | cons a r ih =>
    rcases a with ⟨x,w⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (single_test h t ht hd hv.1)
    have hu := ih hv.2
    simp only [evaluate,mass,moment,Nat.cast_add,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,mul_add,sum_add_distrib]
    unfold evaluate at hu
    simp_rw [show ∀ j, 2 * coeff (A t) j * ((w:ℝ) * sample D (abscissa D x) j) =
      w * (2 * coeff (A t) j * sample D (abscissa D x) j) from fun _ => by ring, ← Finset.mul_sum]
    linarith only [hp,hu]

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
