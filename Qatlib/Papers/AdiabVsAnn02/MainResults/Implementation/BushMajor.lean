/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation of coefficient envelopes under position multiplication

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- A sum inherits the sum of the two coefficient bounds. -/
theorem Major.add (h : Major A f) (h' : Major B g) : Major (A+B) (f+g) := by
  intro k i
  rw [Pi.add_apply,Pi.add_apply]
  have ht := mul_le_mul_of_nonneg_left (abs_add_le (f i) (g i)) (pow_pos (mark_pos i) k).le
  rw [mul_add] at ht
  exact ht.trans (add_le_add (h _ _) (h' _ _))

/-- Effect of a scalar with prescribed absolute bound. -/
theorem Major.smul (h : Major A f) (hx : |x| ≤ L) : Major (L • A) (x • f) := by
  intro k i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,mul_left_comm]
  exact mul_le_mul hx (h _ _) (mul_nonneg (pow_pos (mark_pos _) _).le (abs_nonneg _))
    ((abs_nonneg _).trans hx)

/-- A coefficient can be bounded with the weight of any neighbor in the band. -/
theorem Major.near (h : Major A f) (k : ℕ) (hc : Close i j) :
    mark i^k * |f j| ≤ 5^k*A k := by
  have ht := pow_le_pow_left₀ (mark_pos i).le hc.ratio k
  rw [mul_pow] at ht
  refine (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k j) (by positivity)

/-- An envelope after one coordinate multiplication. -/
def nextBound (A : ℕ → ℝ) (k : ℕ) := 5^(k+1)*A (k+1)

/-- Position multiplication loses at most one power of decay. -/
theorem Major.next (h : Major A f) (n : ℕ) : Major (nextBound A) (positionOp n f) := by
  intro k i
  have hp := mark_pos i
  have ht (j : ℕ) (hc : Close i j) : |f j| ≤ nextBound A k/mark i^(k+1) :=
    (le_div_iff₀' (pow_pos hp _)).mpr (h.near _ hc)
  have hr : mark i ≤ mark i^2 := by
    rw [sq]
    exact le_mul_of_one_le_left hp.le (mark_ge _)
  have hw := position_local n i f (mark_ge i) hr (ht (i-1) ⟨by omega,by omega⟩)
    (ht i ⟨by omega,by omega⟩) (ht (i+1) ⟨by omega,by omega⟩)
  refine (mul_le_mul_of_nonneg_left hw (pow_pos hp k).le).trans_eq ?_
  rw [← mul_assoc,← pow_succ,mul_div_cancel₀ _ (pow_pos hp _).ne']

/-- Iterated bounds independent of the spin length. -/
def powerBound (A : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => A
  | k+1 => nextBound (powerBound A k)

/-- Each fixed position power preserves rapid decay uniformly. -/
theorem Major.power (h : Major A f) (n k : ℕ) :
    Major (powerBound A k) (Correction.power n k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.next n

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
