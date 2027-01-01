/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Book

@[expose] public section

/-!
# Reversible address exclusion and candidate verification from one original query
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Matrix
open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search

variable {X : Type} [Fintype X] [DecidableEq X]
variable {F : X → Bool} {L : Finset X}

/-- The gate for a classical record is fixed by the measured history. The
store may be written into any chosen blank basis vector. -/
theorem write (L : Finset X) (blank : Store X L.card) :
    ∃ U ∈ unitaryGroup (Store X L.card) ℂ,
      ApplyGate U (Ket blank) = Ket (entries L) := by
  have hi : Function.Involutive (Equiv.swap blank (entries L)) := by
    intro x
    simp
  exact ⟨_, permMatrix_unitary hi, by rw [applyGate_permMatrix_ket hi, Equiv.swap_apply_left]⟩

/-- One original phase query and a reversible membership phase exactly
realize the residual mark. The address store remains in the same state. -/
theorem mask (hL : L ⊆ sourceMarked F) (ψ : QState X) :
    ApplyGate (PhaseOracle present)
      (ApplyGate (PhaseOracle (fun p : X × Store X L.card => F p.1))
        (TensorState ψ (Ket (entries L)))) =
      TensorState (ApplyGate (preparedMark (sourceMarked (remaining F L))) ψ)
        (Ket (entries L)) := by
  rw [reflection_eq]
  funext p
  obtain ⟨x, R⟩ := p
  simp only [applyGate_phaseOracle, TensorState, Qatlib.Foundations.PureStateMath.Ket]
  by_cases he : R = entries L
  · subst R
    rw [← toggle hL x]
    have hh (a b : Bool) (z : ℂ) :
        (if b then (-1 : ℂ) else 1) * ((if a then (-1 : ℂ) else 1) * z) =
          (if a ^^ b then (-1 : ℂ) else 1) * z := by
      cases a <;> cases b <;> simp
    simp only [ite_true, mul_one]
    exact hh _ _ _
  simp [he]

/-- A validation uses one original bit query and the membership flip.
It leaves both the candidate and its address store in place. -/
theorem check (hL : L ⊆ sourceMarked F) (x : X) :
    let V : Circuit ((X × Store X L.card) × Bool) := [.query, .gate (BitOracleOn present)]
    IsUnitaryCircuit V ∧ QueryCount V = 1 ∧
      Run (BitOracleOn (fun p => F p.1)) V (Ket ((x, entries L), false)) =
        Ket ((x, entries L), remaining F L x) := by
  intro V
  refine ⟨by simp [V, bitOracleOn_unitary], rfl, ?_⟩
  unfold V
  rw [run_query, run_gate, run_nil,
    applyGate_bitOracleOn_ket, applyGate_bitOracleOn_ket]
  rw [← toggle hL x]
  simp

end Qatlib.Papers.QCounting98.MainResults.Strike
