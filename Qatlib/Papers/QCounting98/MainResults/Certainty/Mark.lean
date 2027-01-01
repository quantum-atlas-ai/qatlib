/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Search.Evaluations

@[expose] public section

/-!
# Two Boolean queries implement an arbitrary unit phase on marked basis labels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Certainty

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The only fixed gate between computing and uncomputing the mark acts on the
response wire and contains no dependence on the Boolean predicate. -/
def responsePhase (I : Type) [DecidableEq I] (u : ℂ) :
    Matrix (I × Bool) (I × Bool) ℂ :=
  diagonal (fun p => if p.2 then u else 1)

/-- Query, phase the answer, and uncompute. -/
def markWord (I : Type) [DecidableEq I] (u : ℂ) : Circuit (I × Bool) :=
  [.query, .gate (responsePhase I u), .query]

/-- A unit phase gives a legal gate on the response bit. -/
theorem response_unitary (u : ℂ) (hu : ‖u‖ = 1) :
    responsePhase I u ∈ unitaryGroup (I × Bool) ℂ := by
  rw [responsePhase, mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  have he : u * (starRingEnd ℂ) u = 1 := by
    rw [mul_comm]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    norm_num
  simp only [Pi.star_apply]
  split <;> simp [he]

/-- For a clean input bit, the output is exactly the desired phase adjustment on the
marked projection and the answer bit has returned to zero. -/
theorem mark_action (F : I → Bool) (u : ℂ) (ψ : QState I) :
    Run (BitOracleOn F) (markWord I u) (TensorState ψ (Ket false)) =
      TensorState (ψ + (u-1) •
        (fun i => if i ∈ sourceMarked F then ψ i else 0)) (Ket false) := by
  funext p
  obtain ⟨i, b⟩ := p
  simp only [markWord, run_query, run_gate, run_nil, applyGate_bitOracleOn]
  rw [responsePhase, ApplyGate, mulVec_diagonal, applyGate_bitOracleOn]
  cases b <;> cases h : F i <;>
    simp [BitFlip, TensorState, Qatlib.Foundations.PureStateMath.Ket, sourceMarked, h]
  ring

/-- The last marked phase costs two Boolean calls and a single fixed gate. -/
theorem mark_resources (I : Type) [Fintype I] [DecidableEq I] (u : ℂ) (hu : ‖u‖ = 1) :
    IsUnitaryCircuit (markWord I u) ∧ QueryCount (markWord I u) = 2 ∧
      GateCount (markWord I u) = 1 := by
  simp [markWord, response_unitary u hu]

end Qatlib.Papers.QCounting98.MainResults.Certainty
