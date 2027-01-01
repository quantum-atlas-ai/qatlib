/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Rungs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact images under the three printed harmonic generators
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

/-- The two printed squares and the anticommutator, with
multiplication by i as in the displayed basis. -/
def positionTerm : Operator (Wave 1) := Complex.I • (X₁ * X₁)

/-- The printed kinetic direction. -/
def momentumTerm : Operator (Wave 1) := Complex.I • (P₁ * P₁)

/-- The printed dilation direction. -/
def mixedTerm : Operator (Wave 1) := Complex.I • (X₁ * P₁ + P₁ * X₁)

/-- Two lowerings give the polynomial factor 4n(n−1),
including the ground and first excited cases. -/
theorem two_lower (n : ℕ) :
    down (down (rung n)) = (4*(n:ℂ)*((n:ℂ)-1)) • rung (n-2) := by
  match n with
  | 0 => simp [rung,mode_down]
  | 1 => rw [lower,map_smul,show rung 0 = mode 0 by rfl,mode_down];simp
  | n+2 =>
    rw [lower,map_smul,lower,← mul_smul]
    push_cast
    congr 1
    ring

/-- Four times the position square in ladder form. -/
theorem position_image (n : ℕ) : positionTerm (rung n) =
    (Complex.I/4) • (rung (n+2) + (4*(n:ℂ)+2) • rung n +
      (4*(n:ℂ)*((n:ℂ)-1)) • rung (n-2)) := by
  have h (f : Wave 1) : (4:ℂ) • X₁ (X₁ f) =
      up (up f) + (2:ℂ) • energyOp 1 f + down (down f) := by
    simp only [up,down,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,harmonic_apply]
    module
  rw [positionTerm,LinearMap.smul_apply,Module.End.mul_apply,← two_lower,
    show rung (n+2) = up (up (rung n)) by rfl]
  have he := h (rung n)
  rw [energy] at he
  rw [show X₁ (X₁ (rung n)) = (4:ℂ)⁻¹ • ((4:ℂ) • X₁ (X₁ (rung n))) from
    (inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0) _).symm,he]
  module

/-- The kinetic square has the opposite off-diagonal signs. -/
theorem momentum_image (n : ℕ) : momentumTerm (rung n) =
    (Complex.I/4) • (-rung (n+2) + (4*(n:ℂ)+2) • rung n -
      (4*(n:ℂ)*((n:ℂ)-1)) • rung (n-2)) := by
  have hh : momentumTerm (rung n) + positionTerm (rung n) =
      Complex.I • energyOp 1 (rung n) := by
    rw [momentumTerm,positionTerm,harmonic_eq,twiceEnergy,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,smul_add]
    exact add_comm _ _
  rw [position_image,energy] at hh
  rw [eq_sub_of_add_eq hh]
  module

/-- The anticommutator changes occupation by two, without
a diagonal contribution. -/
theorem mixed_image (n : ℕ) : mixedTerm (rung n) =
    (1/2:ℂ) • ((4*(n:ℂ)*((n:ℂ)-1)) • rung (n-2) - rung (n+2)) := by
  rw [← two_lower,show rung (n+2) = up (up (rung n)) by rfl]
  simp only [mixedTerm,momentum,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.mul_apply,up,down,LinearMap.sub_apply,map_add,map_sub,map_smul]
  rw [smul_add,← mul_smul,← mul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,one_smul]
  module


end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
