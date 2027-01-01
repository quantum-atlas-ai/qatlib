/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Potential
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The canonical operators and the full mixed commutator on Schwartz space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory
variable {M : ℕ}

open LineDeriv

/-- The ordinary unit vector of the i-th physical mode. -/
def unit (i : Fin M) : Configuration M := EuclideanSpace.single i 1

/-- Real position coordinate as a continuous linear functional. -/
def coordinate (i : Fin M) : Configuration M →L[ℝ] ℝ := (innerSL ℝ).flip (unit i)

/-- The inner product presentation agrees with coordinate evaluation. -/
theorem coordinate_eval (i : Fin M) (x : Configuration M) : coordinate i x = x i := by
  change inner ℝ x (EuclideanSpace.single i 1) = _
  rw [EuclideanSpace.inner_single_right,one_mul]
  rfl

/-- The derivative of a coordinate in a canonical basis direction. -/
theorem coordinate_unit (i j : Fin M) : coordinate i (unit j) = if i = j then 1 else 0 := by
  rw [coordinate_eval,unit,EuclideanSpace.single,PiLp.single_apply]

/-- Position on the smooth domain is multiplication by the
original real variable. -/
def position (i : Fin M) : Operator (Wave M) :=
  observable (coordinate i) (coordinate i).hasTemperateGrowth

/-- Pointwise action of the position operator. -/
@[simp] theorem position_eval (i : Fin M) (f : Wave M) (x : Configuration M) :
    position i f x = (x i:ℂ)*f x := by
  rw [position,observable_eval,coordinate_eval]

/-- The spatial derivative in the original i-th coordinate. -/
def derivative (i : Fin M) : Operator (Wave M) :=
  (lineDerivOpCLM ℂ (SchwartzMap (Configuration M) ℂ) (unit i)).toLinearMap

/-- Momentum uses the convention −i times the partial derivative. -/
def momentum (i : Fin M) : Operator (Wave M) := -Complex.I • derivative i

/-- Ordinary one-variable differentiation along a coordinate
line gives the stated derivative on D. -/
theorem line_derivative (i : Fin M) (f : Wave M) (x : Configuration M) :
    HasDerivAt (fun t : ℝ => f (x+t • unit i)) (derivative i f x) 0 :=
  (f.raw.hasFDerivAt x).hasLineDerivAt (unit i)

/-- Coordinate multiplication satisfies the exact product rule
on every complex Schwartz function. -/
theorem derivative_product (i j : Fin M) (f : Wave M) (x : Configuration M) :
    derivative j (position i f) x =
      (coordinate i (unit j):ℂ)*f x + (x i:ℂ)*derivative j f x := by
  let L := Complex.ofRealCLM.comp (coordinate i)
  have hp : HasDerivAt (fun t : ℝ => L (x+t • unit j)) (coordinate i (unit j):ℂ) 0 :=
    L.hasFDerivAt.hasLineDerivAt (unit j)
  have hh : HasDerivAt (fun t : ℝ => L (x+t • unit j)*f (x+t • unit j))
      ((coordinate i (unit j):ℂ)*f (x+(0:ℝ) • unit j) +
        L (x+(0:ℝ) • unit j)*derivative j f x) 0 := hp.mul (line_derivative j f x)
  have he : (fun t : ℝ => L (x+t • unit j)*f (x+t • unit j)) =
      fun t : ℝ => position i f (x+t • unit j) := by
    funext t
    change (coordinate i (x+t • unit j):ℂ)*_ = _
    rw [position_eval,coordinate_eval]
  have hd := (line_derivative j (position i f) x).deriv
  rw [← he,hh.deriv,zero_smul,add_zero] at hd
  rw [← hd]
  change _ + (coordinate i x:ℂ) * _ = _
  rw [coordinate_eval i x]

/-- The positions commute on the common invariant domain. -/
theorem positions_commute (i j : Fin M) : ad (position i) (position j) = 0 := by
  apply LinearMap.ext
  intro f
  apply Wave.ext
  intro x
  change (position i (position j f) - position j (position i f)) x = 0
  rw [sub_eval,position_eval,position_eval,position_eval,position_eval,sub_eq_zero]
  exact mul_left_comm _ _ _

/-- The zero wave has value zero at every spatial coordinate. -/
@[simp] theorem zero_eval (x : Configuration M) : (0 : Wave M) x = 0 := rfl

/-- The canonical mixed relation, with its full factor of i,
holds on all Schwartz inputs in every number of modes. -/
theorem canonical_bracket (i j : Fin M) :
    ad (position i) (momentum j) = if i = j then Complex.I • (1 : Operator (Wave M)) else 0 := by
  apply LinearMap.ext
  intro f
  apply Wave.ext
  intro x
  change (position i (momentum j f) - momentum j (position i f)) x = _
  simp only [sub_eval,position_eval,momentum,LinearMap.smul_apply,complex_eval,derivative_product,
    coordinate_unit]
  split <;> simp <;> ring

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
