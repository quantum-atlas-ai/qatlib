/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessary physical time for uniform tracking at q = 3

The threshold in n is independent of the evolution and its duration.
The estimate applies to Eq. (20) with the corrected driver and s=t/T.
It concerns tracking on the entire path. It places no such condition
on a procedure required only to succeed at the endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Filter Real
open scoped Topology

private theorem window_small : ∀ᶠ n : ℕ in atTop, width n ≤ 1/10000 := by
  have hh : Tendsto (fun n : ℕ => exp (-1/8160102)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [eventually_ge_atTop 10000,hh.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/10000))] with n hn he
  refine (width_bounds hn).2.trans ?_
  change exp (-1/8160102)^n < 1/10000 at he
  rw [← exp_nat_mul,show (n:ℝ)*(-1/8160102) = -(n:ℝ)/8160102 by ring] at he
  exact he.le

private theorem polynomial_small :
    ∀ᶠ n : ℕ in atTop, 40000*(n:ℝ)^5 ≤ exp ((n:ℝ)/16320204) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 5
    (exp_pos (-1/16320204)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul 40000
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change 40000*((n:ℝ)^5*exp (-1/16320204)^n) < 1 at hn
  rw [← exp_nat_mul,show (n:ℝ)*(-1/16320204) = -((n:ℝ)/16320204) by ring,
    exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul] at hn
  exact hn.le

/-- Uniform tracking of instantaneous Hamming-weight measurement
probabilities to ℓ¹ error 1/1000 requires exponentially long physical
time. This holds for every sufficiently large n, with q fixed at 3. -/
theorem exponential_time :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, ∀ ψ : ℝ → Fin (n+1) → ℂ, Evolution T ψ →
      TracksProbabilities ψ (1/1000) → exp ((n:ℝ)/16320204) ≤ T := by
  filter_upwards [eventually_ge_atTop 1000000,window_small,polynomial_small] with n hn hw hp
  intro T ψ he ht
  apply le_of_mul_le_mul_right _ (exp_pos ((n:ℝ)/16320204))
  rw [← exp_add,show (n:ℝ)/16320204+n/16320204 = n/8160102 by ring]
  exact (finite_time hn hw he ht).trans (by linarith only [mul_le_mul_of_nonneg_left hp he.1.le])

/-- In particular, tracking a ground state up to global phase within
Euclidean distance 1/2000 throughout the path has the same necessary
exponential lower bound for the duration of the actual evolution. -/
theorem exponential_tracking_time :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, ∀ ψ : ℝ → Fin (n+1) → ℂ, Evolution T ψ →
      TracksState ψ (1/2000) → exp ((n:ℝ)/16320204) ≤ T := by
  filter_upwards [exponential_time] with n hn
  intro T ψ he ht
  exact hn T ψ he (state_implies_probabilities he ht)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
