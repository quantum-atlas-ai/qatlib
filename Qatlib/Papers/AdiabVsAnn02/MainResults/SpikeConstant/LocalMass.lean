/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Stirling
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Detuning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform binomial mass asymptotics on the minimizing sequence

The exact ratio to the resonant probability has a quadratic deficit.
The detuning estimate offsets the growth of the exponent m.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Real Set Filter
open scoped Topology

/-- Multiplicative change of the central probability for one block. -/
def ratio (p : ℝ) := (4*p)*(4*(1-p)/3)^3

/-- The ratio of the two central atoms occurs to the power m. -/
theorem atom_ratio (m : ℕ) (p : ℝ) :
    atom m p = atom m (1/4)*ratio p^m := by
  unfold atom mass
  rw [show 4*m-m=3*m by omega,pow_mul,pow_mul,ratio]
  have he : (1/4:ℝ)*(1-1/4)^3*((4*p)*(4*(1-p)/3)^3) = p*(1-p)^3 := by ring
  rw [mul_assoc (Nat.choose (4*m) m:ℝ),← mul_pow,← he]
  rw [mul_pow ((1/4:ℝ)*(1-1/4)^3),mul_pow]
  ring

/-- A two-sided estimate that sharpens the earlier half-mass bound. -/
theorem ratio_pow {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (m : ℕ) :
    1-detune m p ≤ ratio p^m ∧ ratio p^m ≤ 1 := by
  have hx := hp.1
  have hy := sub_pos.mpr hp.2
  have hq : 0 ≤ ratio p := by unfold ratio;positivity
  constructor
  · have h₁ : 1-(4*p-1)^2 ≤ ratio p := by
      rw [← sub_nonneg,show ratio p-(1-(4*p-1)^2) = (4*p-1)^2*(4*p)*(10-4*p)/27 by
        unfold ratio;ring]
      have ha : 0 < 10-4*p := by linarith
      positivity
    have h₂ := one_add_mul_le_pow (show -(2:ℝ) ≤ ratio p-1 by linarith) m
    rw [add_sub_cancel] at h₂
    unfold detune
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m)]
  · have hh : ratio p ≤ 1 := by
      rw [← sub_nonneg,show 1-ratio p = (4*p-1)^2*((4*p-5)^2+2)/27 by unfold ratio;ring]
      positivity
    exact pow_le_one₀ hq hh

/-- The same normalized atom limit holds at any sequence of actual minima. -/
theorem Minimizes.mass_limit {d : ℝ} {u : ℕ → ℝ} (h : Minimizes d u) (hd : 0 < d) :
    Tendsto (fun m : ℕ => √(m:ℝ) * atom m (bias d (u m))) atTop (𝓝 central) := by
  have hh := (h.centered hd).const_sub 1
  rw [sub_zero] at hh
  have hr : Tendsto (fun m => ratio (bias d (u m))^m) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
    · filter_upwards [h.inside hd] with m hm using (ratio_pow (interior hd hm) m).1
    · filter_upwards [h.inside hd] with m hm using (ratio_pow (interior hd hm) m).2
  have ht := atom_limit.mul hr
  rw [mul_one] at ht
  exact ht.congr fun m => by rw [atom_ratio m (bias d (u m)),mul_assoc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
