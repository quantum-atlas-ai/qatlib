/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Five
public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Six
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact constant pulse count for the harmonic oscillator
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

/-- A deterministic pulse list for any signed physical time.
The first reduction is modulo 4π, preserving the full phase.
No energy cutoff, input state or error tolerance enters the list. -/
def exactList (t : ℝ) : List (Gate (Hilbert 1)) :=
  let u := reduced t
  if u = 0 then []
  else if u = 2*π then endList
  else if |u| < π then shortList u
  else halfList u

/-- The list has at most six entries, including the singular endpoint. -/
theorem exact_length (t : ℝ) : (exactList t).length ≤ 6 := by
  unfold exactList
  dsimp only
  split_ifs <;> simp only [endList,shortList,halfList,List.length_cons,List.length_nil] <;> decide

/-- All factors are signed real-time exponentials of one of
the two original physical terms. -/
theorem exact_allowed (t : ℝ) : ∀ G ∈ exactList t, Allowed (generators 2) G := by
  unfold exactList
  dsimp only
  split_ifs
  · simp
  · exact end_allowed
  · exact short_allowed _
  · exact half_allowed _

/-- Evaluation on all of L² agrees with harmonic evolution,
including at every representative boundary. -/
theorem exact_eval (t : ℝ) (z : Hilbert 1) : product (exactList t) z = evolution 1 t z := by
  rw [← reduced_eq t]
  unfold exactList
  dsimp only
  split_ifs with h₀ h₂ h
  · rw [h₀,(solves 1).1]
    rfl
  · rw [h₂,full_turn,six]
  · rw [three h]
    rfl
  · have hl := reduced_mem t
    exact five (abs_lt.mpr ⟨hl.1,lt_of_le_of_ne hl.2 h₂⟩) _

/-- Exact constant-size simulation for every time with no
projection, generator-domain or precision restrictions. -/
theorem uniform (t : ℝ) :
    Solution (generators 2) t (exactList t) ∧ (exactList t).length ≤ 6 := by
  refine ⟨⟨exact_allowed t,unique_target 1,fun U hu => ?_⟩,exact_length t⟩
  rw [EvenCore.agree (d := 1) hu (solves 1)]
  exact LinearIsometryEquiv.ext (exact_eval t)

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
