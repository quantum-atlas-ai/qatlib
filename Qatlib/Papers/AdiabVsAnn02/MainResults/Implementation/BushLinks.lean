/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPowers
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform ladder coefficients with the boundary of the finite spin included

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

/-- A positive occupation weight starting at one. -/
def mark (i : ℕ) : ℝ := (i:ℝ)+1

/-- A single scaled link written uniformly on and beyond both boundaries. -/
def bond (n : ℕ) (x : ℝ) := √(x*(1-x/N n))

/-- The weight controls the constant sequence. -/
theorem mark_ge (i : ℕ) : 1 ≤ mark i := le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Strict positivity even in the vacuum. -/
theorem mark_pos (i : ℕ) : 0 < mark i := zero_lt_one.trans_le (mark_ge _)

/-- Exact tridiagonal formula, including the sign of the position operator. -/
theorem position_row (n i : ℕ) (f : ℕ → ℝ) :
    positionOp n f i = pivot*f i-width*(bond n i*f (i-1)+bond n (mark i)*f (i+1)) := by
  obtain ⟨ha,hb⟩ := links_normalized n i
  simp only [positionOp,Pi.add_apply,Pi.smul_apply,smul_eq_mul,op,bond,mark,← ha,← hb]
  ring

/-- Every link is bounded by the limiting ladder amplitude, even above
the last physical occupation. -/
theorem bond_le (hx : 0 ≤ x) (n : ℕ) : bond n x ≤ √x := by
  apply sqrt_le_sqrt
  linarith only [mul_nonneg hx (div_nonneg hx (size_pos n).le)]

/-- A uniform first-order rate in reciprocal spin length. The expression
also covers an omitted link whose index has passed the truncation. -/
theorem bond_rate (hx : 0 ≤ x) (n : ℕ) :
    N n*(√x-bond n x) ≤ √x*x := by
  have hn := size_pos n
  have hy : 1-x/N n ≤ √(1-x/N n) := by
    rcases le_total (1-x/N n) 0 with hh|hh
    · exact hh.trans (sqrt_nonneg _)
    apply (sq_le_sq₀ hh (sqrt_nonneg _)).mp
    rw [sq_sqrt hh,sq]
    exact mul_le_of_le_one_left hh (sub_le_self _ (div_nonneg hx hn.le))
  have ht := mul_le_mul_of_nonneg_left hy (sqrt_nonneg x)
  rw [← sqrt_mul hx] at ht
  rw [bond]
  have hz := mul_le_mul_of_nonneg_left ht hn.le
  rw [mul_sub,mul_one,mul_comm (√x) (_ / _),mul_sub,← mul_assoc (N n) (_ / _) _,mul_div_cancel₀ _ hn.ne']
    at hz
  linarith only [hz]

/-- Couplings increase with the size at every fixed occupation. -/
theorem bond_mono (hx : 0 ≤ x) (hn : n ≤ m) : bond n x ≤ bond m x := by
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hx
  have ht : N n ≤ N m := by unfold N;gcongr
  exact sub_le_sub_left (div_le_div_of_nonneg_left hx (size_pos n) ht) _

/-- Position multiplication respects the zero extension of a finite spin. -/
theorem short_position (hf : Short (n+1) f) : Short (n+1) (positionOp n f) := by
  intro i hi
  have he : N n ≤ i := by unfold N;exact_mod_cast hi
  have hp := size_pos n
  have hz : bond n i = 0 :=
    sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr ((one_le_div hp).mpr he)))
  rw [position_row,hf _ hi,hf (i+1) (by omega),hz]
  ring

/-- The same support property holds for every power. -/
theorem short_power (hf : Short (n+1) f) (k : ℕ) : Short (n+1) (power n k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact short_position ih

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
