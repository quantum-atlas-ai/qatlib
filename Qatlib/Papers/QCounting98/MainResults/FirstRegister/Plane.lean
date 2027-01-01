/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.FirstRegister.Orbit

@[expose] public section

/-!
# The printed first-register test need not preserve either invariant span
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.FirstRegister

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.QCounting98.MainResults.Boundary

/-- The good part of the prepared state for the first-register predicate. -/
def good := Collapse start marked

/-- The bad part for the same predicate. -/
def bad := Collapse start firstZeroSet

theorem components :
    good = vec 0 0 (1/2) 0 ∧ bad = vec (1/2) h 0 0 ∧ start = good + bad := by
  constructor
  · funext i
    obtain ⟨i,j⟩ := i
    cases i <;> cases j <;> simp [good, start, prepared, collapse_apply, marked, vec]
  constructor
  · funext i
    obtain ⟨i,j⟩ := i
    cases i <;> cases j <;> simp [bad, start, prepared, collapse_apply, firstZeroSet, vec]
  funext i
  obtain ⟨i,j⟩ := i
  cases i <;> cases j <;> simp [good, bad, collapse_apply, firstZeroSet, marked]

/-- Taking the arbitrary input of the four-vector span to be `start` reduces
it to this pair. Even `start` itself leaves the claimed invariant subspace. -/
theorem leaves_span :
    start ∈ Submodule.span ℂ ({good, bad} : Set (QState (Bool × Bool))) ∧
    ApplyGate Q start ∉ Submodule.span ℂ ({good, bad} : Set (QState (Bool × Bool))) := by
  rw [Submodule.mem_span_pair, Submodule.mem_span_pair, step_start]
  refine ⟨⟨1, 1, by simpa using components.2.2.symm⟩, ?_⟩
  rintro ⟨a, b, he⟩
  have hb := congrFun he (false, true)
  simp [components.1, components.2.1, vec, Qatlib.Foundations.PureStateMath.Ket, h_ne] at hb
  have ha := congrFun he (false, false)
  simp [components.1, components.2.1, vec, Qatlib.Foundations.PureStateMath.Ket, hb] at ha

/-- Neither (7) nor (8) describes this legal iterate. These are also tests
of (3)–(6) at the prepared column and phases `-1`. -/
theorem both_components_fail :
    let a : ℂ := (MeasureProb start marked : ℂ)
    ApplyGate Q good ≠ (1-2*a) • good - (2*a) • bad ∧
      ApplyGate Q bad ≠ (1-2*a) • bad + (2*(1-a)) • good := by
  intro a
  have ha : a = 1/4 := by unfold a start; rw [initial]; norm_num
  rw [ha, components.1, components.2.1, step, step]
  constructor <;> intro he <;>
    have hh := congrFun he (false, false) <;> norm_num [vec, square] at hh

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
