/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A translated comparison spin in the critical time window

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

/-- A narrow interval containing the limiting minimizers in the quadratic coordinate. -/
def Band (a : ℝ) := a ∈ Set.Icc (0.20308:ℝ) 0.203281

/-- Spin width chosen to separate the third harmonic level. -/
def width : ℝ := 0.28

/-- Translation giving a nearly centered harmonic lower comparison. -/
def pivot : ℝ := 0.386

/-- The position measured from the quartic origin on the translated spin. -/
def site (n i : ℕ) := location n width i + pivot

/-- The part left after subtracting the translated harmonic potential. -/
def rest (a x : ℝ) := quartic a x - Hermite.slope width/2*((x-pivot)/width)^2

/-- A centered version of the derivative of the potential with respect to detuning. -/
def probe (x : ℝ) := x^2-0.25

/-- The width is positive. -/
theorem width_pos : 0 < width := by norm_num [width]

/-- A common harmonic slope at every finite size. -/
theorem slope_range : Hermite.slope width ∈ Set.Icc (0.24498:ℝ) 0.245 :=
  by
    have hh := NumberData.kinetic_bounds
    norm_num [NumberData.den,Set.mem_Icc] at hh
    unfold Hermite.slope width
    norm_num [Set.mem_Icc]
    constructor <;> linarith only [hh.1,hh.2]

/-- Uniform inequalities on the two coefficients of the tilted well. -/
theorem well_coefficients : 1.704 ≤ fourthPower ∧ Hermite.bias ∈ Set.Icc (1.2068:ℝ) 1.2069 := by
  have hh := NumberData.fourth_bounds
  have hb := NumberData.bias_bounds
  norm_num [NumberData.den,Set.mem_Icc] at hh hb
  exact ⟨by linarith only [hh.1],by constructor <;> linarith only [hb.1,hb.2]⟩

/-- A lower bound that controls the size of the centered perturbation on true states. -/
theorem well_bound (ha : Band a) (x : ℝ) :
    1.7*probe x^2-0.46 ≤ quartic a x := by
  obtain ⟨hu,hb⟩ := well_coefficients
  have ht : Hermite.bias^2 ≤ 1.2069^2 := pow_le_pow_left₀ (by linarith only [hb.1]) hb.2 2
  rw [quartic,probe]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_right ha.1 (sq_nonneg x),sq_nonneg (2*1.05*x-Hermite.bias),
    sq_nonneg x,ht,show 0 ≤ x^4 by positivity]

/-- Removing the harmonic part costs less than 0.51 in oscillator units. -/
theorem rest_bound (ha : Band a) (x : ℝ) : -0.51 ≤ rest a x := by
  obtain ⟨hu,hb⟩ := well_coefficients
  have hs : Hermite.slope width/2/width^2 ≤ 1.563 := by
    have ht := slope_range.2
    rw [div_le_iff₀ (by norm_num [width] : 0 < width^2)]
    unfold width at *
    linarith only [ht]
  have he : Hermite.slope width/2*((x-pivot)/width)^2 ≤ 1.563*(x-0.386)^2 := by
    rw [div_pow,← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have ht : (2*1.563*0.386-Hermite.bias)^2 ≤ 0.001^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.001)]
    exact abs_le.mpr ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  rw [rest,quartic]
  linarith only [he,ht,mul_le_mul_of_nonneg_right hu (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_right ha.1 (sq_nonneg x),sq_nonneg (1.704*x^2-0.681),
    sq_nonneg (0.002*x+(2*1.563*0.386-Hermite.bias)),sq_nonneg x]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
