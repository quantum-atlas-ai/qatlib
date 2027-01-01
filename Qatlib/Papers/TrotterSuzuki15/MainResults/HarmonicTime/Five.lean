/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Three
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Five pulses from two half-arcs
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
open Coupled

/-- Three shears for a single arc of time t. -/
def shortList (t : ℝ) :=
  [potentialKick (outer 1 t), kineticKick (sine 1 t), potentialKick (outer 1 t)]

/-- The single arc uses only the original two Hamiltonian terms. -/
theorem short_allowed (t : ℝ) : ∀ G ∈ shortList t, Allowed (generators 2) G := by
  simp [shortList,potential_allowed,kinetic_allowed]

/-- Joining two copies of a half-arc merges the neighboring
potential shears and leaves exactly five charges. -/
def halfList (t : ℝ) :=
  let a := outer 1 (t/2)
  let b := sine 1 (t/2)
  show List (Gate (Hilbert 1)) from [potentialKick a,kineticKick b,potentialKick (a+a),kineticKick b,potentialKick a]

/-- The middle merged duration is permitted. -/
theorem half_allowed (t : ℝ) : ∀ G ∈ halfList t, Allowed (generators 2) G := by
  simp [halfList,potential_allowed,kinetic_allowed]

/-- Five pulses suffice throughout the open interval (−2π,2π).
An arc of exactly π therefore creates no singularity. -/
theorem five (ht : |t| < 2*π) (z : Hilbert 1) :
    product (halfList t) z = evolution 1 t z := by
  have hh : |t/2| < π := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)];linarith
  have he := (solves 1).2.1 (t/2) (t/2) z
  rw [add_halves,three hh,three hh] at he
  rw [he]
  simp only [halfList,product,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl,id_eq,potential_add]

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
