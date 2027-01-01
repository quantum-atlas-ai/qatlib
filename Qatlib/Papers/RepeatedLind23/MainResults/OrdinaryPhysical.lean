/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryChannel

@[expose] public section

/-!
# The ordinary oracle model for the paper's physical label set

The label of the free bath Hamiltonian is present for every nonnegative
or signed frequency. Its action is explicitly known, even if its
coefficient and hence the amplitude in the preparation are zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.Direct
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.LCU

variable {k : ℕ}

/-- Both physical labels retained in a single local register. -/
abbrev Labels (L k : ℕ) := Label L k × Label L k

/-- Equality on the pair of labels, avoiding a long inferred instance chain. -/
scoped instance pairEq (l k : ℕ) : DecidableEq (Label l k × Label l k) :=
  inferInstanceAs (DecidableEq (Label l k × Label l k))

/-- The signal input initializes both copies to the free-bath label. -/
def origin (L k : ℕ) : Labels L k := (start L k,start L k)

/-- An ordinary two-oracle word at one location. -/
abbrev SequenceAt (D L k : ℕ) := List (Letter (Label L k) (Fin D × Fin 2))

/-- Known action of the reference label, independent of the supplied lists. -/
def reference (D : ℕ) (ω : ℝ) := coefficientPhase (ω : ℂ) • ((1 : Operator D) ⊗ₖ pauliZ)

/-- The free bath label supplies exactly the reference matrix. -/
theorem reference_action (m : ℕ) (a : Terms D L) (v : Terms D k) (ω τ : ℝ) :
    phaseAbsorbed (weight m a v ω τ) (branch a v) (start L k) = reference D ω := rfl

/-- At zero frequency the reference branch still acts by a known Pauli. -/
theorem reference_zero (D : ℕ) : reference D 0 = (1 : Operator D) ⊗ₖ pauliZ := by
  simp [reference]

/-- The actual word with the ordinary preparation and selection oracles
substituted, written in the register order of the bath-layout construction. -/
def localGate (m : ℕ) (a : Terms D L) (v : Terms D k) (ω τ : ℝ) (b : SequenceAt D L k) :=
  let c := weight m a v ω τ
  packed (execute (prepare (Fin D × Fin 2) (start L k) c)
    (select (phaseAbsorbed c (branch a v))) b)

/-- Local certificate tying the two instruction lists together. -/
def Replaces (m : ℕ) (a : Terms D L) (v : Terms D k) (ω τ : ℝ)
    (d : ℕ) (w : Word D L k) (b : SequenceAt D L k) :=
  Implements (start L k) (weight m a v ω τ) (branch a v) (reference D ω) τ d w b

/-- Ordinary access is sufficient for every direct pulse. There is no
extra hypothesis about a controllable input oracle. -/
theorem replacement {a : Terms D L} {v : Terms D k} {ω τ : ℝ}
    {d : ℕ} {w : Word D L k}
    (h : Produced (start L k) (weight m a v ω τ) τ d w) :
    ∃ b, Replaces m a v ω τ d w b :=
  transfer h (branch a v) (branch_unitary a v) (reference_action m a v ω τ)

/-- The grouped ordinary circuit is a unitary on the full local register. -/
theorem replacement_unitary {a : Terms D L} {v : Terms D k} {ω τ : ℝ}
    {d : ℕ} {w : Word D L k} {b : SequenceAt D L k}
    (h : Replaces m a v ω τ d w b) :
    localGate m a v ω τ b ∈ Matrix.unitaryGroup _ ℂ :=
  packed_unitary (J := Label L k) (I := Fin D × Fin 2) h.2.2.1

/-- One ordinary physical pulse has exactly the reduced action of its
logical counterpart, with no residual ancilla error. -/
theorem replacement_channel {a : Terms D L} {v : Terms D k} {ω τ : ℝ}
    {d : ℕ} {w : Word D L k} {b : SequenceAt D L k}
    (h : Replaces m a v ω τ d w b) (B : Operator 2) :
    channel (localGate m a v ω τ b * initial (I := Fin D × Fin 2) (origin L k)) B =
      channel (columns m a v ω τ w) B :=
  same_channel (start L k) h.2.2.2.1 B

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
