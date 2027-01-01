/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduction and composition of weighted pointwise estimates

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

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- Constant array on the physical lattice. -/
theorem const_spread (x : ℝ) : Spread 0 (fun _ _ => x) := (constant_rate x).spread

/-- A bound without any power of the scale. -/
theorem spread_zero (h : ∀ᶠ n in atTop, ∀ i, i ≤ n → |H n i| ≤ C) : Spread 0 H :=
  (const_spread C).le (h.mono fun _ hh i hi => (hh i hi).trans (le_abs_self _))

/-- Drop excess powers of the small parameter. -/
theorem Spread.lower (h : Spread p H) (hle : k ≤ p) : Spread k H := by
  obtain ⟨l,C,hC,h⟩ := h
  refine ⟨l,C,hC,?_⟩
  filter_upwards [h] with n hn i hi
  exact (hn i hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (core_pos n).le (core_le_one n) hle)
      hC.le) (pow_pos (scaleAt_pos _ _) _).le)

/-- A constant multiple preserves any order. -/
theorem Spread.left (h : Spread p H) (x : ℝ) : Spread p (fun n i => x*H n i) := by
  simpa only [Nat.zero_add] using (const_spread x).mul h

/-- Multiplication on the other side by a fixed scalar. -/
theorem Spread.right (h : Spread p H) (x : ℝ) : Spread p (fun n i => H n i*x) :=
  h.mul (const_spread x)

/-- Reversing signs does not affect pointwise control. -/
theorem Spread.neg (h : Spread p H) : Spread p (fun n i => -H n i) :=
  h.le (Eventually.of_forall fun _ _ _ => (abs_neg _).le)

/-- Subtracting two weighted arrays of the same order. -/
theorem Spread.sub (h : Spread p H) (g : Spread p G₁) :
    Spread p (fun n i => H n i-G₁ n i) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

/-- Polynomial powers, with their exact additional scale orders. -/
theorem Spread.pow (h : Spread p H) (k : ℕ) : Spread (p*k) (fun n i => H n i^k) := by
  induction k with
  | zero => simpa using const_spread 1
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

/-- A bounded array divided by a uniformly positive denominator remains bounded. -/
theorem Spread.ratio (h : Spread p H) (hc : 0 < C)
    (he : ∀ᶠ n in atTop, ∀ i, i ≤ n → C ≤ G₁ n i) :
    Spread p (fun n i => H n i/G₁ n i) := by
  apply (h.right C⁻¹).le
  filter_upwards [he] with n hn i hi
  rw [abs_div,abs_mul,abs_inv,abs_of_pos hc,abs_of_pos (hc.trans_le (hn i hi)),← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc (hn i hi)

/-- Cancel an exact common factor of the critical scale. -/
theorem spread_cancel (h : Spread (p+k) (fun n i => core n^k*H n i)) : Spread p H := by
  obtain ⟨l,C,hC,h⟩ := h
  refine ⟨l,C,hC,?_⟩
  filter_upwards [h] with n hn i hi
  have hp := pow_pos (core_pos n) k
  have hh := hn i hi
  rw [abs_mul,abs_of_pos hp,pow_add] at hh
  apply le_of_mul_le_mul_left _ hp
  exact hh.trans_eq (by ring)

/-- The linear scale and its powers can be moved through the estimate. -/
theorem Spread.divide_core (h : Spread (p+k) H) : Spread p (fun n i => H n i/core n^k) := by
  apply spread_cancel (k := k)
  exact h.congr (Eventually.of_forall fun _ _ _ =>
    (mul_div_cancel₀ _ (pow_pos (core_pos _) k).ne').symm)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
