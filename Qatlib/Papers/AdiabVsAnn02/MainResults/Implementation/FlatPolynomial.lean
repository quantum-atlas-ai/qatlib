/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatBoth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No finite exponential rate with a polynomial prefactor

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

open Filter

/-- A positive exponential model with an arbitrary real power cannot
fall faster than an exponential of fixed rate on integer sizes. -/
theorem envelope {A : ℝ} (ha : 0 < A) (p S : ℝ) (hn : 1 ≤ n) :
    exp (-((|log A|+|p|+S)*(n:ℝ))) ≤ A*(n:ℝ)^p*exp (-S*n) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul (by positivity)
    (exp_pos _).ne',log_exp,log_mul ha.ne' (by positivity),log_rpow hp]
  have hv := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (abs_nonneg p)
  have hu := mul_le_mul_of_nonneg_right (neg_abs_le p) (log_nonneg h)
  linarith only [hv,hu,neg_abs_le (log A),le_mul_of_one_le_right (abs_nonneg (log A)) h,
    abs_nonneg p]

/-- The same infinite sequence defeats every proposed polynomial times
a finite exponential, even with an arbitrarily small fixed positive constant. -/
theorem beats {A : ℝ} (ha : 0 < A) (p S : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < cube_min (width k) ∧ cube_min (width k) ≤ minimum (width k) ∧
      minimum (width k) < A*(width k:ℝ)^p*exp (-S*width k) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (16*(5+(|log A|+|p|+S)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 6] with k hkn hk
  obtain ⟨_,hm,hn⟩ := range k
  obtain ⟨hx,hy,hz⟩ := actual hk
  have hw : 1 ≤ width k := by omega
  have hc : 5-(k:ℝ)/16 < -(|log A|+|p|+S) := by
    linarith only [hN,show (N:ℝ) ≤ k by exact_mod_cast hkn]
  refine ⟨hx,hy,lt_of_le_of_lt hz (lt_of_lt_of_le ?_ (envelope ha p S hw))⟩
  rw [exp_lt_exp,← neg_mul]
  exact mul_lt_mul_of_pos_right hc (by positivity)

/-- In particular a polynomial lower estimate on all sufficiently large
full-space problems is impossible for this integer family. -/
theorem no_lower {A : ℝ} (ha : 0 < A) (p S : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^p*exp (-S*n) ≤ cube_min n := by
  intro h
  obtain ⟨k,⟨_,hu,hv⟩,hs⟩ := ((beats ha p S).and (unbounded.eventually h)).exists
  exact (hu.trans_lt hv).not_ge hs

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
