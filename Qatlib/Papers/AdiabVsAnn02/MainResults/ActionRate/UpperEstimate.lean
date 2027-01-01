/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Decay
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.PairLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit finite comparison at a core edge
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

variable {r : ℝ}

/-- The unscaled edge coefficient is at most cubic in the number of bits. -/
theorem Mode.hopping_bound (h : Mode q n s x) (hk : k < n) :
    hopping n k s ≤ (n:ℝ)^3 := by
  have hn := h.1
  have ht : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith
  apply (edge_scale hn h.time.2 hk).2.trans
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ h.time.1)).trans hh)
    (Nat.cast_nonneg _)

/-- A decay rate for both incident amplitudes gives twice the rate for the flux. -/
theorem Mode.flux_bound (h : Mode q n s x) (hk : k < n)
    (hl : x k ≤ 2*exp (-(n*r))) (hr : x (k+1) ≤ 2*exp (-(n*r))) :
    flux n s x k ≤ 4*(n:ℝ)^3*exp (n*(-2*r)) := by
  have ht := mul_le_mul hl hr (h.pos hk).le (by positivity)
  apply (mul_le_mul (h.hopping_bound hk) ht
    (mul_pos (h.pos hk.le) (h.pos hk)).le (by positivity)).trans_eq
  rw [show (n:ℝ)*(-2*r) = -(n*r)+ -(n*r) by ring,exp_add]
  ring

/-- Two nonnegligible peaks suffice to compare the gap with any
intervening edge, with a quadratic polynomial factor. -/
theorem Mode.from_flux (h : Mode q n s x) (hi : i ≤ k) (hj : k < j) (hj' : j ≤ n)
    (hl : Large n x i) (hr : Large n x j) :
    symGapAt q n s ≤ 32*(n:ℝ)^2*flux n s x k := by
  have hn := h.1
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (2*((n:ℝ)+1))^2 ≤ (4*n)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hn']) _
  have hx : 1 ≤ 16*(n:ℝ)^2*(x i*x j)^2 := by
    have he := one_le_mul_of_one_le_of_one_le hl hr
    linarith only [he,mul_le_mul_of_nonneg_right hh (sq_nonneg (x i*x j))]
  have hp := symmetric_positive_at h.2.1 (by omega : 3 ≤ n) h.time.2.le
  linarith only [mul_le_mul_of_nonneg_left hx hp.le,
    mul_le_mul_of_nonneg_left (h.edge_upper hi hj hj') (sq_nonneg (n:ℝ))]

/-- Physical gap estimate with all polynomial losses displayed. -/
theorem Mode.upper_estimate (h : Mode q n s x) (hi : i ≤ k) (hj : k < j) (hj' : j ≤ n)
    (hl : Large n x i) (hr : Large n x j)
    (h₁ : x k ≤ 2*exp (-(n*r))) (h₂ : x (k+1) ≤ 2*exp (-(n*r))) :
    symGapAt q n s ≤ 128*(n:ℝ)^5*exp (n*(-2*r)) := by
  refine (h.from_flux hi hj hj' hl hr).trans ?_
  apply (mul_le_mul_of_nonneg_left (h.flux_bound (hj.trans_le hj') h₁ h₂)
    (by positivity : 0 ≤ 32*(n:ℝ)^2)).trans_eq
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
