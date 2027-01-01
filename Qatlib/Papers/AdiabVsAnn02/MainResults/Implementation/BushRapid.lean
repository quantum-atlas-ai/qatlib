/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform rapid decay of the two low occupation columns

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

/-- One sequence of constants controlling all polynomially weighted sup norms. -/
def Major (B f : ℕ → ℝ) := ∀ k i, mark i^k * |f i| ≤ B k

variable {B : ℕ → ℝ}

/-- Any valid family of majorants is nonnegative at every order. -/
theorem Major.nonneg (h : Major B f) (k : ℕ) : 0 ≤ B k :=
  (mul_nonneg (pow_pos (mark_pos _) k).le (abs_nonneg _)).trans (h k 0)

/-- A single sequence of constants works over all finite spin sizes, both
indices, every choice of phase and every parameter in the regular set. -/
theorem rapid : ∃ B : ℕ → ℝ, ∀ n a (P : Doublet n a) q (f : ℕ → ℝ),
    Regular P → Dual n f (P.vec q) → Short (n+1) f → Major B f := by
  choose B hB h using raised_bound
  refine ⟨B,fun n a P q f hr hd hs k i => ?_⟩
  by_cases hi : i ≤ n
  · have hm : raised k f i^2 ≤ mass₁ n (raised k f) :=
      single_le_sum (f := fun j => raised k f j^2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hi))
    have hh := sq_le_sq.mp (hm.trans (h k n a P q f hr hd hs))
    rwa [raised,abs_mul,abs_of_pos (pow_pos (mark_pos i) k),abs_of_pos (hB k)] at hh
  rw [hs i (by omega),abs_zero,mul_zero]
  exact (hB k).le

/-- Uniform bound on the inverse-square sum by a telescoping comparison. -/
theorem inverse_square (n : ℕ) :
    (∑ i ∈ range n, (1:ℝ)/mark i^2) ≤ 2-2/mark n := by
  induction n with
  | zero => norm_num [mark]
  | succ n ih =>
    have he : mark (n+1) = mark n+1 := by simp [mark]
    have hp := mark_pos n
    have ht : (1:ℝ)/mark n^2 ≤ 2/mark n-2/(mark n+1) := by
      field_simp
      linarith only [mark_ge n]
    rw [sum_range_succ,he]
    linarith only [ih,ht]

/-- Pointwise decay gives a size-independent mass estimate. -/
theorem Major.mass (h : Major B f) (n : ℕ) : mass₁ n f ≤ (2*B 1)^2 := by
  have hh (i : ℕ) : f i^2 ≤ B 1^2*(1/mark i^2) := by
    have ht := h 1 i
    rw [pow_one] at ht
    have hp := mark_pos i
    have hu := pow_le_pow_left₀ (mul_nonneg hp.le (abs_nonneg _)) ht 2
    rw [mul_pow,sq_abs] at hu
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
    exact hu
  have hv := sum_le_sum (s := range (n+1)) fun i _ => hh i
  rw [← mul_sum] at hv
  refine hv.trans ?_
  have ht := (inverse_square (n+1)).trans (sub_le_self _ (div_nonneg zero_le_two
    (mark_pos _).le))
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (B 1)),sq_nonneg (B 1)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
