/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Layout
public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Budget

@[expose] public section

/-!
# A linear upper bound in the exact gate model of the separated tables
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.NamedGates

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {n b N : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.SignLogic

variable {g : ℕ} {t : ℝ}

/-- Translate the ordinary list of one-qubit gates and CNOTs with the
chosen data encoding into the model used by the counting bound. -/
theorem count {T : Module.End ℂ (Operator (dim W))} (hb : 2 ≤ b)
    (hc : Native.Realized (data W) b T g) :
    ∃ k ≤ g, ∃ u : Program W (Fin b) k, (realize u).map = T :=
  transfer (Fintype.equivFin W).symm _ (fun _ _ => rfl) (by omega) hc

/-- Every truth table admits an exact implementation with linear cost
at every time, using the same clean ancillas and final trace as in
the ordinary two-body counting argument. -/
theorem table_program (f : Table n) (ht : 0 ≤ t) :
    ∃ w ≤ 7*2^n, ∃ k ≤ linearPrice*2^n, ∃ u : Program (Sites n) (Fin w) k,
      (realize u).map = (input (family f)).spec.flow t ht := by
  obtain ⟨w,hw,hb,h⟩ := tables f ht
  exact ⟨w,hb,count hw h⟩

/-- Leaving the padded data positions untouched costs nothing. -/
theorem padded_program (f : Table (2*n)) (ht : 0 ≤ t) :
    ∃ w ≤ 7*2^(2*n), ∃ k ≤ linearPrice*2^(2*n),
      ∃ u : Program (Padded n) (Fin w) k,
        (realize u).map = (input (paddedFamily f)).spec.flow t ht := by
  obtain ⟨w,hw,hb,h⟩ := padded_tables f ht
  exact ⟨w,hb,count hw h⟩

end Qatlib.Papers.LindbladSim16.MainResults.NamedGates
