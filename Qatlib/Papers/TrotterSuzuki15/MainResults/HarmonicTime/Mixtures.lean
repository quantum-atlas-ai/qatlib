/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two normalized low superpositions with constructive interference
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

/-- Express a squared norm via the complex inner product. -/
theorem image_sq {a : ℝ} (h : inner ℂ f f = (a:ℂ)) : ‖f‖^2 = a := by
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- A state on levels 0 and 2 before normalization. -/
def evenPair := rung 2 + rung 0

/-- A state on levels 0 and 4 before normalization. -/
def spacedPair := rung 4 - rung 0

/-- The squared norm of the first input is nine. -/
theorem even_size : ‖evenPair‖^2 = 9 := by
  apply image_sq
  simp only [evenPair,inner_add_left,inner_add_right,pairing]
  norm_num [Nat.factorial]

/-- The squared norm of the second input is 385. -/
theorem spaced_size : ‖spacedPair‖^2 = 385 := by
  apply image_sq
  simp only [spacedPair,inner_sub_left,inner_sub_right,pairing]
  norm_num [Nat.factorial]

/-- The position images of levels 0 and 2 interfere constructively. -/
theorem even_image : ‖positionTerm evenPair‖^2 = 363/4 := by
  apply image_sq
  rw [evenPair,map_add,position_image,position_image]
  simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,pairing]
  norm_num [Nat.factorial,map_ofNat,Complex.ext_iff]

/-- The relative minus sign on levels 0 and 4 makes the
anticommutator outputs reinforce one another at level 2. -/
theorem spaced_image : ‖mixedTerm spacedPair‖^2 = 16322 := by
  apply image_sq
  rw [spacedPair,map_sub,mixed_image,mixed_image]
  simp only [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,pairing]
  norm_num [Nat.factorial,map_ofNat,Complex.ext_iff]

/-- Normalized image sizes for both superpositions. -/
theorem measured :
    ‖positionTerm (unitWave evenPair)‖^2 = 121/12 ∧
    ‖mixedTerm (unitWave spacedPair)‖^2 = 16322/385 := by
  rw [unit_image _ even_size even_image,unit_image _ spaced_size spaced_image]
  norm_num

end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
