/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Allowed signed physical shears in the harmonic representation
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

/-- The physical potential shear on L². -/
def potentialKick (s : ℝ) := realize (extend ((Anharmonic.potential 2).act s))

/-- The physical kinetic shear on L². -/
def kineticKick (s : ℝ) := realize (extend ((kinetic_group (0:Fin 1)).choose.act s))

/-- A pulse from either specified group meets the literal
strong-generator and signed-duration requirements. -/
theorem allowed_pulse (g : Flow (Wave 1)) (hg : g ∈ Anharmonic.pulses 2) (s : ℝ) :
    Allowed (generators 2) (realize (extend (g.act s))) := by
  have ha : g.gen ∈ generators 2 := by
    rw [← pulse_generators]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  have hu := realize_group g.generated
  refine ⟨g.gen,ha,s,_,⟨hu,hu.continuous,rfl⟩,?_⟩
  intro W hw
  have hb := hw.1.back.unique
  funext t
  rw [← show retract (W t) = extend (g.act t) from congrFun hb t,realize_retract]

/-- Every real duration is permitted for the potential shear. -/
theorem potential_allowed (s : ℝ) : Allowed (generators 2) (potentialKick s) :=
  allowed_pulse (Anharmonic.potential 2) (by simp [Anharmonic.pulses]) _

/-- Every real duration is permitted for the kinetic shear. -/
theorem kinetic_allowed (s : ℝ) : Allowed (generators 2) (kineticKick s) :=
  allowed_pulse (kinetic_group (0:Fin 1)).choose (by simp [Anharmonic.pulses]) _

/-- Consecutive potential times add as ambient operators. -/
theorem potential_add (s t : ℝ) (z : Hilbert 1) :
    potentialKick (s+t) z = potentialKick s (potentialKick t z) :=
  (realize_group (Anharmonic.potential 2).generated).2.1 s t z

/-- The exact oscillator relations for the two physical shear
groups, with the factors one half as in the Hamiltonian. -/
theorem pair :
    Oscillator (Anharmonic.potential 2).gen (kinetic_group (0:Fin 1)).choose.gen := by
  rw [potential_gen,(kinetic_group (0:Fin 1)).choose_spec,pow_two]
  simpa only [diagonalPart,Fin.sum_univ_one,square] using (canonical 1).diagonal_pair

/-- The short-arc infinitesimal generator is exactly −iH. -/
theorem pair_sum :
    (kinetic_group (0:Fin 1)).choose.gen + (1:ℝ) • (Anharmonic.potential 2).gen = (generators 2).sum := by
  rw [one_smul,potential_gen,(kinetic_group (0:Fin 1)).choose_spec]
  simp only [generators,List.sum_cons,List.sum_nil,add_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
