/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.UniformTail
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Schwartz ladder identities for the physical oscillator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- The annihilation operator without the factor of √2. -/
def down : Operator (Wave 1) := X₁ + D₁

/-- The creation operator without the factor of √2. -/
def up : Operator (Wave 1) := X₁ - D₁

/-- On Schwartz space, differentiation is skew for the L² pairing. -/
theorem skew_derivative : Skew D₁ := by
  have h := momentum_skew (M := 1) 0
  rwa [momentum,← mul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at h

/-- The creation operator pairs with the annihilation operator. -/
theorem adjoint_up (f g : Wave 1) :
    inner ℂ f (up g) = inner ℂ (down f) g := by
  rw [up,down,LinearMap.sub_apply,LinearMap.add_apply,inner_sub_right,inner_add_left,
    symmetry ((canonical 1).position 0),skew_derivative,sub_neg_eq_add]

/-- The same adjoint identity in the opposite orientation. -/
theorem adjoint_down (f g : Wave 1) :
    inner ℂ f (down g) = inner ℂ (up f) g := by
  rw [up,down,LinearMap.sub_apply,LinearMap.add_apply,inner_add_right,inner_sub_left,
    symmetry ((canonical 1).position 0),skew_derivative,sub_eq_add_neg]

/-- The one-dimensional product rule as an equality of waves. -/
theorem derivative_coordinate (f : Wave 1) : D₁ (X₁ f) = f + X₁ (D₁ f) := by
  apply Wave.ext
  intro x
  change D₁ (X₁ f) x = f x + X₁ (D₁ f) x
  rw [derivative_product,position_eval,coordinate_unit,ite_eq_left rfl,Complex.ofReal_one,one_mul]

/-- Differential expression for twice the harmonic Hamiltonian. -/
theorem harmonic_apply (f : Wave 1) : energyOp 1 f = X₁ (X₁ f) - D₁ (D₁ f) := by
  rw [harmonic_eq,twiceEnergy,LinearMap.add_apply,Module.End.mul_apply,
    Module.End.mul_apply,momentum,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    ← mul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul,sub_eq_add_neg]

/-- Creation after annihilation subtracts the ground energy. -/
theorem up_down (f : Wave 1) : up (down f) = energyOp 1 f - f := by
  rw [up,down,LinearMap.sub_apply,LinearMap.add_apply,map_add,map_add,derivative_coordinate,
    harmonic_apply]
  abel

/-- The reversed product adds the ground energy. -/
theorem down_up (f : Wave 1) : down (up f) = energyOp 1 f + f := by
  rw [up,down,LinearMap.add_apply,LinearMap.sub_apply,map_sub,map_sub,derivative_coordinate,
    harmonic_apply]
  abel

/-- Norm relation in the physical inner product. -/
theorem up_norm (f : Wave 1) : ‖up f‖^2 = ‖down f‖^2 + 2*‖f‖^2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [adjoint_up (up f),adjoint_down (down f),down_up,up_down,inner_add_left,inner_sub_left,
    map_sub,map_add]
  ring

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
