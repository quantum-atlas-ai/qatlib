/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Normalize
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact squared image norms on all number levels used in the test
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
namespace Height
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {f g : Wave 1}

/-- Squared image norm for the position square up to level four. -/
theorem position_levels (hn : n ≤ 4) : ‖positionTerm (mode n)‖^2 =
    (6*(n:ℝ)*(n+1)+3)/4 := by
  apply normalize
  interval_cases n <;>
    rw [position_image] <;>
    simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,pairing] <;>
    norm_num [Nat.factorial,map_ofNat,Complex.ext_iff]


/-- Squared image norm for the momentum square up to level four. -/
theorem momentum_levels (hn : n ≤ 4) : ‖momentumTerm (mode n)‖^2 =
    (6*(n:ℝ)*(n+1)+3)/4 := by
  apply normalize
  interval_cases n <;>
    rw [momentum_image] <;>
    simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_neg_left,inner_neg_right,pairing] <;>
    norm_num [Nat.factorial,map_ofNat,Complex.ext_iff]


/-- Squared image norm for the anticommutator up to level four. -/
theorem mixed_levels (hn : n ≤ 4) : ‖mixedTerm (mode n)‖^2 =
    2*(n:ℝ)*(n+1)+2 := by
  apply normalize
  interval_cases n <;>
    rw [mixed_image] <;>
    simp only [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,pairing] <;>
    norm_num [Nat.factorial,map_ofNat,Complex.ext_iff]


end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
