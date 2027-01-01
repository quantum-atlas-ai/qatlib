/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.VerifierWords
public import Qatlib.Papers.BndErrSearch03.MainResults.Events

@[expose] public section

/-!
# Measured outputs of reversible verifier circuits

An experiment in [HoyerMoscaDeWolf2003, Section 3] starts from a
specified basis state and reads a function of the output record.
The record type can grow at each round. Products implement fresh runs
with deferred measurement.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

/-- A circuit with a finite working basis, a fixed blank and a classical
readout. Its gate family and call count are certified by one derivation. -/
structure Experiment (V : Verifier X I W) (Y : Type) where
  /-- Full computational record, including all workspace. -/
  Record : Type
  /-- The basis is finite. -/
  [finite : Fintype Record]
  /-- Basis labels can be compared. -/
  [decide : DecidableEq Record]
  /-- Initial basis label. -/
  seed : Record
  /-- Matrix executed on each hidden input. -/
  run : X → Gate Record
  /-- Classical postprocessing of the measured record. -/
  read : Record → Y
  /-- Number of applications of the checker or its inverse. -/
  calls : ℕ
  /-- Only the centralized verifier primitives have access to the input. -/
  circuit : Uses V run calls

attribute [instance] Experiment.finite Experiment.decide

namespace Experiment

variable (P : Experiment V Y)

/-- The complete state in the computational basis, before any measurement. -/
def state (x : X) : QState P.Record := fun r => P.run x r P.seed

/-- Probability of an event on the classical output. -/
def prob (x : X) (f : Y → Bool) : ℝ := mass (P.state x) (fun r => f (P.read r))

/-- The experiment's matrix is unitary at every input. -/
theorem unitary (x : X) : P.run x ∈ unitaryGroup P.Record ℂ := P.circuit.unitary x

/-- The state used for the readout is the result of the verifier circuit
on its actual initial basis state. -/
theorem state_eq (x : X) : P.state x = ApplyGate (P.run x) (Ket P.seed) :=
  funext fun i => (applyGate_eq_mulVec_ket (P.run x) P.seed i).symm

/-- Born probabilities of the complete record sum to one. -/
theorem normalized (x : X) : Normalized (P.state x) := column_normalized (P.unitary x) P.seed

/-- Nonnegativity of every measured output event. -/
theorem nonneg (x : X) (f : Y → Bool) : 0 ≤ P.prob x f := mass_nonneg _ _

/-- Every measured output probability is at most one. -/
theorem le_one (x : X) (f : Y → Bool) : P.prob x f ≤ 1 := mass_le_one (P.normalized x) _

/-- A complementary event has probability one minus the event probability. -/
theorem complement (x : X) (f : Y → Bool) :
    P.prob x (fun y => !(f y)) = 1 - P.prob x f := mass_not (P.normalized x) _

/-- Implication on readouts gives the same order on their probabilities. -/
theorem mono (x : X) {f g : Y → Bool} (h : ∀ y, f y → g y) :
    P.prob x f ≤ P.prob x g := mass_mono _ (fun r => h (P.read r))

/-- Postprocess the classical output without changing the circuit or its cost. -/
def map (f : Y → Z) : Experiment V Z :=
  ⟨P.Record, P.seed, P.run, f ∘ P.read, P.calls, P.circuit⟩

/-- Two circuits on disjoint registers with a joint output. -/
def pair (Q : Experiment V Z) : Experiment V (Y × Z) :=
  ⟨P.Record × Q.Record, (P.seed, Q.seed), fun x => TensorGate (P.run x) (Q.run x),
   fun r => (P.read r.1, Q.read r.2), P.calls + Q.calls, P.circuit.tensor Q.circuit⟩

/-- A batch of fresh independent runs, with all record entries retained. -/
def copies (n : ℕ) : Experiment V (Fin n → Y) :=
  ⟨Fin n → P.Record, fun _ => P.seed, fun x => parallelCheck n (P.run x),
   fun rs i => P.read (rs i), n * P.calls, P.circuit.copies n⟩

/-- The event read after a map is the pullback of that event to the original output. -/
theorem map_prob (x : X) (f : Y → Z) (g : Z → Bool) :
    (P.map f).prob x g = P.prob x (fun y => g (f y)) := rfl

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
