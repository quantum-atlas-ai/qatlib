/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Measurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential physical tracking time with every fixed admissible penalty
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Filter
open scoped Topology

private theorem absorb (q : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      θ ≤ 8*sizeBound q n*T*Tracking.width n → exp ((n:ℝ)/16320204) ≤ T := by
  have hw := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (exp_pos (-1/16320204)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul
      (8*((q:ℝ)+2))
  rw [mul_zero] at hw
  filter_upwards [hw.eventually (gt_mem_nhds hθ),eventually_ge_atTop 10000] with n h hn
  change 8*((q:ℝ)+2)*((n:ℝ)^3*exp (-1/16320204)^n) < θ at h
  rw [← exp_nat_mul,show (n:ℝ)*(-1/16320204) = -((n:ℝ)/16320204) by ring,
    exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)] at h
  intro T hT he
  have hv := (Tracking.width_bounds hn).2
  have hp : 0 < sizeBound q n := by
    have hn' : 0 < n := by omega
    unfold sizeBound
    positivity
  have ht := he.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at ht
  apply le_of_mul_le_mul_left _ (mul_pos hθ (exp_pos ((n:ℝ)/16320204)))
  rw [mul_assoc,← exp_add,show (n:ℝ)/16320204+n/16320204 = n/8160102 by ring]
  unfold sizeBound at ht
  linarith only [ht,mul_le_mul_of_nonneg_right h.le hT.le]

/-- A single positive weight-law accuracy suffices to force exponential
physical duration for every sufficiently large instance of fixed q. -/
theorem law_time (hq : 3 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      TracksLaw q n T ε → exp ((n:ℝ)/16320204) ≤ T := by
  obtain ⟨a,ha,h⟩ := rapid hq
  have hp : 0 < a/bound q := by unfold bound; positivity
  refine ⟨a/bound q/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1000000,h,absorb q hp] with n hn hw ht
  exact fun T hT hc => ht T hT (required hq hn hT hw hc)

/-- State tracking up to a time-dependent phase also requires
exponential duration. The accuracy may depend on q, but is independent
of n, the time parameter and the state compared. -/
theorem state_time (hq : 3 ≤ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      Tracks q n T ε → exp ((n:ℝ)/16320204) ≤ T := by
  obtain ⟨ε,hε,h⟩ := law_time hq
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [h] with n hn
  intro T hT ht
  exact hn T hT (by simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using tracks_law ht)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
