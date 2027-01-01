/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Levels
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Segment
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual anharmonic kinetic and potential exponentials
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


/-- The physical kinetic and potential skew generators
−iP²/2 and −iX^q/2 in the order used for the splitting. -/
def generators (q : ℕ) : List (Operator (Wave 1)) :=
  [square (momentum 0), (-Complex.I/2) • (position 0)^q]

/-- The one-mode Hamiltonian generator is the sum on Schwartz
space, including the factor one half on both summands. -/
theorem sum_generators (q : ℕ) :
    (generators q).sum =
      (-Complex.I/2) • ((momentum (0:Fin 1))^2 + (position (0:Fin 1))^q) := by
  simp [generators,square,pow_two,smul_add]

/-- Powers of position are multiplication by powers of the
real coordinate. -/
theorem position_power (q : ℕ) (v : Wave 1) (a : Configuration 1) :
    ((position (0:Fin 1))^q) v a = (a 0:ℂ)^q * v a := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ',Module.End.mul_apply,position_eval,ih,pow_succ',mul_assoc]

/-- The potential pulse is an actual multiplication group
on the full Schwartz domain for every degree. -/
def potential (q : ℕ) : Flow (Wave 1) :=
  (potentialFlow (fun a => (coordinate (0:Fin 1) a)^q)
    ((coordinate (0:Fin 1)).hasTemperateGrowth.pow q)).scale (-1/2)

/-- The strong derivative of the unprojected polynomial kick. -/
theorem potential_gen (q : ℕ) :
    (potential q).gen = (-Complex.I/2) • (position (0:Fin 1))^q := by
  let a := coordinate (0:Fin 1)
  have he : Schrodinger.observable (fun y => (a y)^q) (a.hasTemperateGrowth.pow q) =
      (position (0:Fin 1))^q := by
    apply LinearMap.ext
    intro v
    apply Wave.ext
    intro y
    rw [observable_eval,position_power,Complex.ofReal_pow]
    simp only [a,coordinate_eval]
  change (-1/2:ℝ) • (Complex.I • Schrodinger.observable (fun y => (a y)^q)
    (a.hasTemperateGrowth.pow q)) = _
  rw [he,← Complex.coe_smul,← mul_smul]
  congr 1
  push_cast
  ring

/-- The two actual groups. The kinetic group comes from
Fourier transport of the corresponding coordinate square. -/
def pulses (q : ℕ) : List (Flow (Wave 1)) :=
  [(kinetic_group (0:Fin 1)).choose,potential q]

/-- This list has exactly the desired generators, in order. -/
theorem pulse_generators (q : ℕ) : (pulses q).map Flow.gen = generators q := by
  simp [pulses,generators,(kinetic_group (0:Fin 1)).choose_spec,potential_gen]

/-- Both physical groups have the polynomial form required
by the finite-order defect estimate. -/
theorem pulse_directions (q : ℕ) :
    ∀ g ∈ pulses q, Direction (position 0) (momentum 0) q g.gen := by
  intro g hg
  have hh : g.gen ∈ generators q := by
    rw [← pulse_generators]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hh
  exact ⟨-Complex.I/2,hh⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
