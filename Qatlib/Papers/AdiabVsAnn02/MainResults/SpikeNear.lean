/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeResonantMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform mass comparison in a neighborhood of resonance

A quartic identity and Bernoulli's inequality avoid replacing the
binomial mass by an asymptotic Gaussian density.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Real Set
variable {m : ℕ} {p : ℝ}

private def ratio (p : ℝ) := (4*p)*(4*(1-p)/3)^3

private theorem mass_ratio (m : ℕ) (p : ℝ) :
    mass (4*m) p m = mass (4*m) (1/4) m*ratio p^m := by
  unfold mass
  rw [show 4*m-m=3*m by omega,pow_mul,pow_mul,ratio]
  calc
    _ = (Nat.choose (4*m) m:ℝ)*(p*(1-p)^3)^m := by rw [mul_pow]; ring
    _ = _ := by
      rw [mul_assoc (Nat.choose (4*m) m:ℝ),← mul_pow,mul_assoc (Nat.choose (4*m) m:ℝ),← mul_pow,
        show (1/4:ℝ)*(1-1/4)^3*((4*p)*(4*(1-p)/3)^3) = p*(1-p)^3 by ring]

private theorem ratio_lower (hp : p ∈ Ioo (0:ℝ) 1) :
    1-(4*p-1)^2 ≤ ratio p := by
  have hh : ratio p-(1-(4*p-1)^2) = (4*p-1)^2*(4*p)*(10-4*p)/27 := by
    unfold ratio
    ring
  rw [← sub_nonneg,hh]
  have hx := hp.1
  have hy : 0 < 10-4*p := by linarith [hp.2]
  positivity

/-- A mean displacement of at most the square root of half the
block count preserves at least half the mass estimate at resonance. -/
theorem near_mass (hm : 0 < m) (hp : p ∈ Ioo (0:ℝ) 1)
    (h : (4*(m:ℝ)*p-m)^2 ≤ (m:ℝ)/2) :
    1/8 ≤ √(m:ℝ)*mass (4*m) p m := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (m:ℝ)*(4*p-1)^2 ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h]
  have h₁ : 0 ≤ ratio p := by
    have hx := hp.1
    have hy := sub_pos.mpr hp.2
    unfold ratio
    positivity
  have h₂ := one_add_mul_le_pow (show -(2:ℝ) ≤ ratio p-1 by linarith) m
  rw [add_sub_cancel] at h₂
  have hh : 1/2 ≤ ratio p^m := by
    linarith only [h₂,he,mul_le_mul_of_nonneg_left (ratio_lower hp) hn.le]
  rw [mass_ratio,← mul_assoc]
  exact (show (1/8:ℝ) ≤ 1/4*(1/2) by norm_num).trans
    (mul_le_mul (resonant_mass hm) hh (by norm_num) (by linarith [resonant_mass hm]))

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
