/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Radial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A radial packet separates a cross potential from the angular direction
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Rotation
open Schrodinger
open scoped ContDiff

/-- The skew angular momentum direction in the two-mode plane. -/
def angular : Operator (Wave 2) :=
  quadratic position momentum (.inl 0) (.inr 1) -
  quadratic position momentum (.inl 1) (.inr 0)

/-- The small change of frame used in the second summand. -/
def shear : Operator (Wave 2) :=
  (1/2:ℝ) • quadratic position momentum (.inl 0) (.inl 0)

/-- The target is the same nonzero cross potential at every
value of the decomposition parameter. -/
def cross : Operator (Wave 2) :=
  quadratic position momentum (.inl 0) (.inl 1)

/-- The angular direction is an admissible quadratic. -/
theorem angular_mem : angular ∈ algebra 2 :=
  (algebra 2).sub_mem (quadratic_mem position momentum _ _)
    (quadratic_mem position momentum _ _)

/-- The auxiliary shear is a real quadratic on the same domain. -/
theorem shear_mem : shear ∈ algebra 2 :=
  (algebra 2).smul_mem _ (quadratic_mem position momentum _ _)

/-- The target lies in the same quadratic Lie algebra. -/
theorem cross_mem : cross ∈ algebra 2 := quadratic_mem position momentum _ _

/-- The infinitesimal effect of the change of frame is exactly
the negative of the cross potential. -/
theorem angular_bracket : ad shear angular = -cross := by
  rw [shear,ad_scale,angular,map_sub,quadratic_bracket (canonical 2),
    quadratic_bracket (canonical 2)]
  norm_num [omega,cross,quadratic_swap position momentum (.inl (1:Fin 2)) (.inl 0)]
  module

/-- The next commutator vanishes, so conjugation is affine. -/
theorem shear_cross : ad shear cross = 0 := by
  rw [shear,ad_scale,cross,quadratic_bracket (canonical 2)]
  simp [omega]

/-- For distinct modes the mixed quadratic is the ordinary product
with the skew factor. -/
theorem distinct (i j : Fin 2) (h : i ≠ j) :
    quadratic position momentum (.inl i) (.inr j) =
      -Complex.I • (position i * momentum j) := by
  have he : position i * momentum j = momentum j * position i :=
    sub_eq_zero.mp ((canonical 2).xp i j |>.trans (ite_eq_right h))
  change (-Complex.I/2) • (position i * momentum j + momentum j * position i) = _
  rw [← he,smul_add,← add_smul,show -Complex.I/2 + -Complex.I/2 = -Complex.I by ring]

/-- Rotations annihilate the chosen radial packet. -/
theorem angular_zero : angular radial = 0 := by
  rw [angular,distinct _ _ (by decide),distinct _ _ (by decide)]
  apply Wave.ext
  intro x
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,sub_eval,
    complex_eval,position_eval,momentum,radial_deriv,zero_eval,Complex.ofReal_mul]
  ring

/-- The target moves this packet already at first order. -/
theorem cross_nonzero : cross radial ≠ 0 := by
  obtain ⟨x,h₀,h₁,hx⟩ := radial_value
  intro h
  have he := congrArg (fun f : Wave 2 => f x) h
  simp [cross,position_pair (canonical 2),← neg_smul,h₀,h₁,hx] at he

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
