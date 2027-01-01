/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentAccumulation

@[expose] public section

/-!
# Drift of the cubic coherence multiplier

A small real decrement controls the accumulation of the imaginary
third-order contribution during a full pass schedule.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin



/-- Multiplier obtained by keeping the actual cubic Taylor term. -/
def scalar (g τ : ℝ) : ℂ :=
  ((1 - τ * g^2 / 2 : ℝ) : ℂ) + ((τ^2 * g^3 / 6 : ℝ) : ℂ) * Complex.I

theorem scalar_bound {g τ : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    ‖scalar g τ‖ ≤ 1 := by
  have hu : τ * g ≤ 1 := (mul_le_of_le_one_right ht.le hg').trans ht'
  have hv : τ * g^2 ≤ 1 := (mul_le_of_le_one_right ht.le (pow_le_one₀ hg.le hg')).trans ht'
  unfold scalar
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1 - τ * g^2 / 2),
    abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ τ * g^2),
    show 0 ≤ τ * g^2 by positivity]

theorem scalar_drift {g τ : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (ht : 0 < τ) (ht' : τ ≤ 1) (n : ℕ) (hn : n * τ ≤ 1 / 16) :
    n * τ^2 * g^3 / 12 ≤ (scalar g τ ^ n).im := by
  have hu : τ * g ≤ 1 := (mul_le_of_le_one_right ht.le hg').trans ht'
  have hv : n * (τ * g^2) ≤ 1 / 16 := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hg.le hg')).trans hn
  have h := CoherentBath.accumulate (τ := τ*g^2) (u := τ*g/3)
    (a := τ*g^2/2) (by positivity) (by positivity) (by linarith) le_rfl
    (by linarith [show 0 ≤ τ*g^2 by positivity]) (scalar g τ)
    (by rw [scalar,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,add_zero]) (by
      rw [scalar,Complex.add_im,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re]
      ring) n hv
  exact le_trans (le_of_eq (by ring)) h.2.2.1

end Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin
