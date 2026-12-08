/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HydroSpinLatt21.GKModel.BesselLatticeEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle-averaged ferromagnetic and antiferromagnetic modes

[Saenz2021HydroSpinLattices], Methods, equations (24)–(26) and
Extended Data Fig. 4, [DOI](https://doi.org/10.1038/s41586-021-03682-1).
For two circular orbits at equal nonzero angular speed, compute the full
orbital average of the signed pair potential for co- and counter-rotation.
Minimizing over the relative phase gives an exact criterion for the preferred
mode and its degeneracy at zeros of the slope or curvature of (J_0).
The comparison concerns the reduced potential on these synchronous motions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HydroSpinLatt21.GKModel

open Qatlib.Papers.HydroSpinLatt21.GKModel
open Real

/-- The neighbour's phase in a synchronous co-rotating or counter-rotating pair.
The offset is the phase difference for co-rotation and the phase sum for counter-rotation. -/
def synchronousPhase (coRotating : Bool) (δ θ : ℝ) : ℝ :=
  if coRotating then δ + θ else δ - θ

/-- Average of the signed coupling potential over a full orbit of the first droplet. -/
def orbitalMeanPotential (a b : ℝ) (coRotating : Bool) (δ : ℝ) : ℝ :=
  (∫ θ in 0..(2 * π), gkPairPotential a b θ (synchronousPhase coRotating δ θ)) / (2 * π)

/-- The coefficient of the phase cosine in the orbit average. -/
def modeCoefficient (a b : ℝ) (coRotating : Bool) : ℝ :=
  if coRotating then a + b else a - b

private theorem potential_quarter_turn_sum (a b δ θ : ℝ) (coRotating : Bool) :
    gkPairPotential a b θ (synchronousPhase coRotating δ θ) +
      gkPairPotential a b (θ + π / 2) (synchronousPhase coRotating δ (θ + π / 2)) =
    a + b - modeCoefficient a b coRotating * cos δ := by
  cases coRotating
  · simp only [synchronousPhase, modeCoefficient, Bool.false_eq_true, ite_false]
    rw [show δ - (θ + π / 2) = (δ - θ) - π / 2 by ring]
    simp only [gkPairPotential, sin_add_pi_div_two, cos_add_pi_div_two,
      sin_sub_pi_div_two, cos_sub_pi_div_two]
    have hc : cos θ * cos (δ - θ) - sin θ * sin (δ - θ) = cos δ := by
      rw [← cos_add, show θ + (δ - θ) = δ by ring]
    calc
      _ = (a + b) / 2 * ((sin θ ^ 2 + cos θ ^ 2) +
            (sin (δ - θ) ^ 2 + cos (δ - θ) ^ 2)) -
          (a - b) * (cos θ * cos (δ - θ) - sin θ * sin (δ - θ)) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, sin_sq_add_cos_sq, hc]; ring
  · simp only [synchronousPhase, modeCoefficient, ite_true]
    rw [← add_assoc δ θ (π / 2)]
    simp only [gkPairPotential, sin_add_pi_div_two, cos_add_pi_div_two]
    have hc : cos θ * cos (δ + θ) + sin θ * sin (δ + θ) = cos δ := by
      rw [mul_comm (cos θ), mul_comm (sin θ), ← cos_sub, add_sub_cancel_right]
    calc
      _ = (a + b) / 2 * ((sin θ ^ 2 + cos θ ^ 2) +
            (sin (δ + θ) ^ 2 + cos (δ + θ) ^ 2)) -
          (a + b) * (cos θ * cos (δ + θ) + sin θ * sin (δ + θ)) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, sin_sq_add_cos_sq, hc]; ring

/-- The exact mean couples the phase difference through `a+b` for
co-rotation and the phase sum through `a-b` for counter-rotation. -/
theorem orbital_mean_potential_eq (a b δ : ℝ) (coRotating : Bool) :
    orbitalMeanPotential a b coRotating δ =
      (a + b - (if coRotating then a + b else a - b) * cos δ) / 2 := by
  let T := 2 * π
  let q := π / 2
  let f (θ : ℝ) := gkPairPotential a b θ (synchronousPhase coRotating δ θ)
  have hper : Function.Periodic f T := by
    intro θ
    change f (θ + 2 * π) = f θ
    cases coRotating
    · simp only [f, synchronousPhase, Bool.false_eq_true, ite_false]
      rw [show δ - (θ + 2 * π) = (δ - θ) - 2 * π by ring]
      simp only [gkPairPotential, cos_add_two_pi, sin_add_two_pi, cos_sub_two_pi, sin_sub_two_pi]
    · simp only [f, synchronousPhase, ite_true]
      rw [← add_assoc δ θ (2 * π)]
      simp only [gkPairPotential, cos_add_two_pi, sin_add_two_pi]
  have hcont : Continuous f := by
    cases coRotating <;> unfold f <;> simp only [gkPairPotential, synchronousPhase,
      Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hshift : (∫ θ in 0..T, f (θ + q)) = ∫ θ in 0..T, f θ := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T q]
    simpa only [zero_add] using hper.intervalIntegral_add_eq q 0
  have hsum :
      (∫ θ in 0..T, (f θ + f (θ + q))) = T * (a + b - modeCoefficient a b coRotating * cos δ) := by
    simp_rw [show ∀ θ, f θ + f (θ + q) = a + b - modeCoefficient a b coRotating * cos δ from
      fun θ => potential_quarter_turn_sum a b δ θ coRotating]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hcont_shift : Continuous (fun θ : ℝ => f (θ + q)) :=
    hcont.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 T)
      (hcont_shift.intervalIntegrable 0 T), hshift] at hsum
  change (∫ θ in 0..T, f θ) / T = (a + b - modeCoefficient a b coRotating * cos δ) / 2
  have hT : T ≠ 0 := mul_ne_zero (by norm_num) pi_ne_zero
  field_simp
  linarith

/-- The least cycle-averaged potential for a rotation mode. -/
def modeMinimum (a b : ℝ) (coRotating : Bool) : ℝ :=
  (a + b - |modeCoefficient a b coRotating|) / 2

/-- The stated minimum is a lower bound for every offset and is attained.
Both offsets `0` and `π` attain it when the corresponding coefficient vanishes. -/
theorem orbital_mode_minimum (a b : ℝ) (coRotating : Bool) :
    (∀ δ, modeMinimum a b coRotating ≤ orbitalMeanPotential a b coRotating δ) ∧
      ∃ δ : ℝ, orbitalMeanPotential a b coRotating δ = modeMinimum a b coRotating := by
  have heq (δ : ℝ) : orbitalMeanPotential a b coRotating δ =
      (a + b - modeCoefficient a b coRotating * cos δ) / 2 :=
    orbital_mean_potential_eq a b δ coRotating
  constructor
  · intro δ
    rw [heq, modeMinimum]
    have h : modeCoefficient a b coRotating * cos δ ≤ |modeCoefficient a b coRotating| := by
      calc
        _ ≤ |modeCoefficient a b coRotating * cos δ| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos δ, cos_le_one δ⟩)
    linarith
  · by_cases h : 0 ≤ modeCoefficient a b coRotating
    · exact ⟨0, by simp [heq, modeMinimum, abs_of_nonneg h]⟩
    · exact ⟨π, by simp [heq, modeMinimum, abs_of_neg (lt_of_not_ge h)]⟩

/-- The minimizing offset is in phase for a positive mode coefficient and
out of phase for a negative one. If the coefficient is zero all offsets tie. -/
theorem orbital_mode_offset_iff (a b δ : ℝ) (coRotating : Bool) :
    orbitalMeanPotential a b coRotating δ = modeMinimum a b coRotating ↔
      let c := if coRotating then a + b else a - b
      (0 < c ∧ cos δ = 1) ∨ (c < 0 ∧ cos δ = -1) ∨ c = 0 := by
  rw [orbital_mean_potential_eq, modeMinimum]
  change (a + b - modeCoefficient a b coRotating * cos δ) / 2 =
      (a + b - |modeCoefficient a b coRotating|) / 2 ↔
    (0 < modeCoefficient a b coRotating ∧ cos δ = 1) ∨
    (modeCoefficient a b coRotating < 0 ∧ cos δ = -1) ∨ modeCoefficient a b coRotating = 0
  generalize modeCoefficient a b coRotating = c
  rcases lt_trichotomy 0 c with h | h | h
  · rw [abs_of_pos h]
    simp only [h, true_and, not_lt_of_gt h, false_and, h.ne', or_false]
    constructor
    · intro heq
      have hprod : c * (cos δ - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h.ne')
    · intro hcos
      rw [hcos, mul_one]
  · subst c
    simp
  · rw [abs_of_neg h]
    simp only [h, true_and, not_lt_of_gt h, false_and, false_or, h.ne, or_false]
    constructor
    · intro heq
      have hprod : c * (cos δ + 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hprod).resolve_left h.ne]
    · intro hcos
      rw [hcos, mul_neg_one]

/-- Co-rotation minimizes the energy strictly better exactly when the two
signed coefficients have the same nonzero sign. -/
theorem ferromagnetic_mode_iff (a b : ℝ) :
    modeMinimum a b true < modeMinimum a b false ↔ 0 < a * b := by
  simp [modeMinimum, modeCoefficient]
  have hcmp : (a + b - |a + b|) / 2 < (a + b - |a - b|) / 2 ↔ |a - b| < |a + b| := by
    constructor <;> intro h <;> linarith
  rw [hcmp, ← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

/-- Counter-rotation minimizes the energy strictly better exactly when the
two signed coefficients have opposite signs. -/
theorem antiferromagnetic_mode_iff (a b : ℝ) :
    modeMinimum a b false < modeMinimum a b true ↔ a * b < 0 := by
  simp [modeMinimum, modeCoefficient]
  have hcmp : (a + b - |a - b|) / 2 < (a + b - |a + b|) / 2 ↔ |a + b| < |a - b| := by
    constructor <;> intro h <;> linarith
  rw [hcmp, ← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

/-- At a zero of either signed coefficient, the two modes have equal optimal energy. -/
theorem orbital_modes_tie_iff (a b : ℝ) :
    modeMinimum a b true = modeMinimum a b false ↔ a = 0 ∨ b = 0 := by
  have heq : (modeMinimum a b true = modeMinimum a b false) ↔
      ¬ modeMinimum a b true < modeMinimum a b false ∧
      ¬ modeMinimum a b false < modeMinimum a b true := by
    simp only [not_lt, le_antisymm_iff, and_comm]
  rw [heq, ferromagnetic_mode_iff, antiferromagnetic_mode_iff,
    not_lt, not_lt, ← le_antisymm_iff, mul_eq_zero]

/-- For positive physical parameters, the product of the curvature and
slope of the actual Bessel profile determines the preferred rotation mode.
The phase boundary is exactly the union of their zero sets. -/
theorem bessel_orbital_modes (F k r L : ℝ)
    (hF : 0 < F) (hk : 0 < k) (hr : 0 < r) (hL : 0 < L) :
    let a := besselAlpha F k r L
    let b := besselBeta F k r L
    let Jcurv := besselJ0Curv (k * L)
    let Jslope := besselJ0Slope (k * L)
    ((modeMinimum a b true < modeMinimum a b false) ↔ 0 < Jcurv * Jslope) ∧
    ((modeMinimum a b false < modeMinimum a b true) ↔ Jcurv * Jslope < 0) ∧
    ((modeMinimum a b true = modeMinimum a b false) ↔ Jcurv = 0 ∨ Jslope = 0) := by
  dsimp only
  rw [ferromagnetic_mode_iff, antiferromagnetic_mode_iff, orbital_modes_tie_iff]
  have ha : 0 < F * k * r := by positivity
  have hb : 0 < F * r / L := by positivity
  have hprod : besselAlpha F k r L * besselBeta F k r L =
      (F * k * r * (F * r / L)) * (besselJ0Curv (k * L) * besselJ0Slope (k * L)) := by
    unfold besselAlpha besselBeta
    ring
  rw [hprod]
  refine ⟨mul_pos_iff_of_pos_left (mul_pos ha hb), ?_, ?_⟩
  · have h : F * k * r * (F * r / L) * (besselJ0Curv (k * L) * besselJ0Slope (k * L)) <
        F * k * r * (F * r / L) * 0 ↔ besselJ0Curv (k * L) * besselJ0Slope (k * L) < 0 :=
      mul_lt_mul_iff_of_pos_left (mul_pos ha hb)
    simpa only [mul_zero] using h
  · simp [besselAlpha, besselBeta, mul_eq_zero, ha.ne', hb.ne']

end Qatlib.Papers.HydroSpinLatt21.GKModel
