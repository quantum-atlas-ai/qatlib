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
# Six signed pulses for the central phase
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

/-- The singular endpoint is handled by three thirds of a turn.
The boundary kicks are merged cyclically as well, leaving six. -/
def endList :=
  let s := 2*π/3
  let A := potentialKick (outer 1 s + outer 1 s)
  let B := kineticKick (sine 1 s)
  show List (Gate (Hilbert 1)) from [B,A,B,A,B,A]

/-- Each endpoint pulse is one allowed summand exponential. -/
theorem end_allowed : ∀ G ∈ endList, Allowed (generators 2) G := by
  simp [endList,potential_allowed,kinetic_allowed]

/-- The six pulses implement a common minus sign. This is an
exact identity of vectors and is not discarded by quotienting
states by their phase. -/
theorem six (z : Hilbert 1) : product endList z = -z := by
  let s := 2*π/3
  let P := potentialKick (outer 1 s)
  have hs : |s| < π := by
    dsimp only [s]
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  have hh : evolution 1 (2*π) (P z) = P (product endList z) := by
    rw [show 2*π = s+(s+s) by unfold s; ring,(solves 1).2.1,(solves 1).2.1,
      three hs,three hs,three hs]
    simp only [endList,product,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.coe_refl,id_eq,
      potential_add,P,s]
  rw [full_turn,← map_neg] at hh
  exact P.injective hh.symm

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
