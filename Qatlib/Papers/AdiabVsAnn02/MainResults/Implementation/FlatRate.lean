/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Excluding a finite logarithmic rate

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- An elementary bound for the contraction per weight. -/
theorem ratio_exp (hk : 6 ≤ k) : ratio k ≤ exp (-((k:ℝ)^2/4)) := by
  have h₂ : (4:ℝ) ≤ exp 2 := by
    have hh : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith
  have h₃ : exp (1/2) ≤ 2 := by
    have hh := add_one_le_exp (-(1/2:ℝ))
    rw [exp_neg,← one_div] at hh
    rw [le_div_iff₀ (exp_pos _)] at hh
    linarith
  have h₄ : exp ((k:ℝ)^2/2) ≤ span k := by
    have h := pow_le_pow_left₀ (exp_pos _).le h₃ (k^2)
    rw [← exp_nat_mul] at h
    unfold span
    push_cast
    push_cast at h
    rwa [mul_one_div] at h
  unfold ratio
  calc
    _ ≤ exp 2 / exp ((k:ℝ)^2/2) := by gcongr
    _ = exp (2-(k:ℝ)^2/2) := (exp_sub _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [show (6:ℝ) ≤ k by exact_mod_cast hk])

/-- The cut is macroscopically short but its exponent per bit diverges. -/
theorem distance (hk : 6 ≤ k) :
    (k:ℝ)/16*width k ≤ span k*((k:ℝ)^2/4) := by
  unfold width point
  push_cast
  have hh : (k:ℝ)/16*((k:ℝ)+2)*2 ≤ (k:ℝ)^2/4 := by
    nlinarith [show (6:ℝ) ≤ k by exact_mod_cast hk]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (span k))]

/-- One simple exponential absorbs all polynomial factors in the finite estimate. -/
theorem polynomial (hk : 6 ≤ k) :
    ((width k:ℝ)+1)^2*(2*stop k*width k) ≤ exp (5*(width k:ℝ)) := by
  have hd := dominates hk
  have hs : (2:ℝ) ≤ span k := by
    have h := one_le_pow₀ (n:=3) (show 1 ≤ (k:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) k])
    linarith
  have ht : stop k ≤ (width k:ℝ) := by
    unfold stop width point
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hl : 2 ≤ stop k := by unfold stop;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hh := add_one_le_exp (width k:ℝ)
  have h₀ : 2 ≤ exp (width k:ℝ) := by linarith
  have h₁ : stop k ≤ exp (width k:ℝ) := by linarith
  have h₂ : (width k:ℝ) ≤ exp (width k:ℝ) := by linarith
  have hp : 0 ≤ stop k := by linarith
  calc
    _ ≤ exp (width k:ℝ)^2*(exp (width k:ℝ)*exp (width k:ℝ)*exp (width k:ℝ)) := by gcongr
    _ = _ := by rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,exp_nat_mul];ring

/-- The estimate is eventually below every fixed exponential in the width. -/
theorem rate (hk : 6 ≤ k) :
    minimum (width k) ≤ exp ((5-(k:ℝ)/16)*width k) := by
  apply (finite hk).2.trans
  have hh := pow_le_pow_left₀ (field_bounds hk).1.le (ratio_exp hk) (span k)
  rw [← exp_nat_mul] at hh
  have ht : 0 < stop k := by unfold stop;positivity
  unfold bound
  rw [← mul_assoc]
  refine (mul_le_mul (polynomial hk) hh (pow_nonneg (field_bounds hk).1.le _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [distance hk]

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
