/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Ladders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The kinetic, potential and symmetrized quadratic generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The position coordinate multiplied by √2. -/
def plus (D : ℕ) : Op D := oscillatorLowering D + raising D

/-- The momentum coordinate multiplied by −i√2. -/
def minus (D : ℕ) : Op D := raising D - oscillatorLowering D

/-- Potential part of the skew oscillator generator. -/
def potential (D : ℕ) : Op D := (-Complex.I/4) • (plus D)^2

/-- Kinetic part of the skew oscillator generator. -/
def kinetic (D : ℕ) : Op D := (Complex.I/4) • (minus D)^2

/-- A normalized closing generator proportional to the symmetrized
product of position and momentum. -/
def mixed (D : ℕ) : Op D := (1/8 : ℂ) • (plus D * minus D + minus D * plus D)

/-- The original finite oscillator terms are retained in their original order. -/
theorem generators (D : ℕ) : oscillatorGenerators D = [potential D,kinetic D] := rfl

/-- A position action needs one extra level. -/
theorem local_plus : Local 1 plus := Local.add local_lower local_raise

/-- A momentum action needs one extra level. -/
theorem local_minus : Local 1 minus := Local.sub local_raise local_lower

/-- A potential action needs two extra levels. -/
theorem local_potential : Local 2 potential :=
  Local.smul (Local.pow local_plus 2) _

/-- A kinetic action needs two extra levels. -/
theorem local_kinetic : Local 2 kinetic :=
  Local.smul (Local.pow local_minus 2) _

/-- Two extra levels also suffice for the symmetrized product. -/
theorem local_mixed : Local 2 mixed :=
  Local.smul (Local.add (Local.mul local_plus local_minus) (Local.mul local_minus local_plus)) _

/-- A choice of the two physical pulse directions. -/
inductive Axis where
  /-- The position-squared pulse. -/
  | position
  /-- The momentum-squared pulse. -/
  | momentum
  deriving DecidableEq

/-- The exact skew generator used by a chosen pulse below the cutoff. -/
def Axis.op : Axis → Family
  | .position => potential
  | .momentum => kinetic

/-- Each pulse generator has support width two. -/
theorem Axis.locality (a : Axis) : Local 2 a.op := by
  cases a
  · exact local_potential
  exact local_kinetic

/-- Both physical pulse directions give unitary finite evolutions. -/
theorem Axis.skew (a : Axis) (D : ℕ) : (a.op D)ᴴ = -a.op D := by
  apply oscillator_generators_skew
  cases a <;> simp [generators,Axis.op]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
