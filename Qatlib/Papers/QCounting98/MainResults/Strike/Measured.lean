/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Word

@[expose] public section

/-!
# Matching every observed Grover probe to the residual-address search law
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

/-- At each measured history the physical probe uses the original Boolean
oracle, a basis state of the address store and a single response qubit.
Tracing out both extra registers preserves every measured event. -/
theorem measured (hL : L ⊆ sourceMarked F)
    (A : Matrix X X ℂ) (hA : A ∈ unitaryGroup X ℂ) (j : X) (k : ℕ) :
    let C := preparedAACircuit A j k
    let W := LiftCircuit (extend L.card C)
    let p := TensorState (TensorState (Ket j) (Ket (entries L))) Minus
    IsUnitaryCircuit W ∧ QueryCount W = k ∧
      ∀ T : Finset X, MeasureProb (Run (BitOracleOn (fun z => F z.1)) W p)
        ((T ×ˢ univ) ×ˢ univ) =
        MeasureProb (Run (preparedMark (sourceMarked (remaining F L))) C (Ket j)) T := by
  intro C W p
  have h := prepared_aa_actual_circuit A j (sourceMarked (remaining F L)) k hA
  obtain ⟨hu, hq, _⟩ := resources L.card C h.1
  refine ⟨hu, hq.trans h.2.1, ?_⟩
  intro T
  unfold W p
  rw [measureProb_run_liftCircuit_bitOracleOn, action hL,
    measureProb_tensorState_left (normalized_ket _)]

end Qatlib.Papers.QCounting98.MainResults.Strike
