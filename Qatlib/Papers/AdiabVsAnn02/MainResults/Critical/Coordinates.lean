/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Phases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distance from the moving well in two coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open Bifurcation
variable {x : ℝ}

/-- Position lies in the interval used for the two-well picture. -/
theorem home_range (hz : z ∈ Set.Icc (0:ℝ) 1) : home z ∈ Set.Icc (0:ℝ) (1/2) := by
  refine ⟨by unfold home; positivity,(div_le_iff₀ (by positivity : 0 < 1+z^2)).mpr ?_⟩
  linarith only [pow_le_one₀ hz.1 hz.2 (n := 2)]

/-- A positive cotangent yields a strictly interior minimum. -/
theorem home_open (hz : 0 < z) : home z ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨by unfold home; positivity,(div_lt_one (by positivity : 0 < 1+z^2)).mpr ?_⟩
  linarith only

/-- The cotangent parametrizes the whole first half in increasing order. -/
theorem home_strict (hx : 0 ≤ x) (hy : x < y) : home x < home y := by
  rw [home,home,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_lt_pow_left₀ hy hx (by decide : (2:ℕ) ≠ 0)]

/-- Home coordinates in increasing order. -/
theorem home_mono (hx : 0 ≤ x) (hy : x ≤ y) : home x ≤ home y := by
  rcases hy.eq_or_lt with rfl|h
  · exact le_rfl
  exact (home_strict hx h).le

/-- The half-angle transverse product in these coordinates. -/
theorem span_home (hz : 0 ≤ z) : span (home z) = z/(1+z^2) := by
  have hh : 0 ≤ home z := by unfold home;positivity
  have hu : home z ≤ 1 := (div_le_one (by positivity : 0 < 1+z^2)).mpr (by linarith)
  apply (sq_eq_sq₀ (show 0 ≤ span (home z) from sqrt_nonneg _) (by positivity)).mp
  rw [span_sq ⟨hh,hu⟩,home]
  field_simp
  ring

/-- Half-angle distance vanishes at the well position. -/
theorem dev_home (hz : 0 ≤ z) : dev (home z) z = 0 := by
  have hh : 0 ≤ home z := by unfold home;positivity
  have hu : home z ≤ 1 := (div_le_one (by positivity : 0 < 1+z^2)).mpr (by linarith)
  rw [dev,sub_eq_zero,← sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg hz (sqrt_nonneg _)),
    sq_sqrt hh,mul_pow,sq_sqrt (sub_nonneg.mpr hu),home]
  field_simp
  ring

/-- The distance multiplier extends continuously across an interior minimum. -/
def factor (u z : ℝ) := (1+z^2)/(√u+z*√(1-u))

/-- Change of variable at and away from the bottom of a well. -/
theorem distance (hu : u ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) :
    dev u z = factor u z*(u-home z) := by
  have hp : 0 < √u+z*√(1-u) := by
    rcases hu.1.eq_or_lt with h|h
    · rw [← h];simp [hz]
    exact add_pos_of_pos_of_nonneg (sqrt_pos.mpr h) (by positivity)
  rw [dev,factor,home]
  field_simp
  linarith only [sq_sqrt hu.1,congrArg (fun t => z^2*t) (sq_sqrt (sub_nonneg.mpr hu.2))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
