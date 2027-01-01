/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Eigenphase
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time reduction for the full oscillator group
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

/-- Harmonic motion is exactly periodic on all of L² after two
full turns. A single turn would lose the common phase. -/
theorem period : Function.Periodic (evolution 1) (4*π) := by
  intro t
  apply LinearIsometryEquiv.ext
  intro z
  rw [show t+4*π = t+(2*π+2*π) by ring,(solves 1).2.1,(solves 1).2.1,full_turn,
    full_turn,neg_neg]

/-- Canonical representative of physical time in (−2π,2π]. -/
def reduced (t : ℝ) : ℝ := toIocMod (by positivity : 0 < 4*π) (-(2*π)) t

/-- The endpoint 2π is kept exactly and the left endpoint is excluded. -/
theorem reduced_mem (t : ℝ) : reduced t ∈ Ioc (-(2*π)) (2*π) := by
  have h := toIocMod_mem_Ioc (by positivity : 0 < 4*π) (-(2*π)) t
  rwa [show -(2*π)+4*π = 2*π by ring] at h

/-- The reduced target is the original target as a unitary,
not merely up to an undetermined scalar. -/
theorem reduced_eq (t : ℝ) : evolution 1 (reduced t) = evolution 1 t := by
  unfold reduced toIocMod
  exact period.sub_zsmul_eq _

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
