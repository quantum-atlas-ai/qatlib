/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Budget
public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Layout

@[expose] public section

/-!
# The same obstruction for the native one-qubit and CNOT lists
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Wires evolution)

variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)

theorem transfer (w : ℕ)
    (gs : List (ReflectionGate (w+Fintype.card (Wires n)))) (hl : reflectionLegal gs) :
    ∃ k ≤ GateCount (reflectionCompile gs), ∃ u : Program (Wires n) (Fin w) k,
      (realize u).map = Circuit.discard (Native.output (data (Wires n)) w gs) := by
  have hn : 2 ≤ w + Fintype.card (Wires n) := by rw [SpinPauli.wires]; omega
  exact NamedGates.transfer (Fintype.equivFin _).symm _ (fun _ _ => rfl) hn
    ⟨gs,hl,queryCount_reflectionCompile gs,le_rfl,rfl⟩

/-- The lower bound holds in the native list model of the positive
physical-time theorem. Each one-qubit gate counts once. -/
theorem native (n : ℕ) :
    ∃ f : Table n, ∀ (w : ℕ) (gs : List (ReflectionGate (w+Fintype.card (Wires n)))),
      reflectionLegal gs →
      finiteDiamondNorm (Circuit.discard (Native.output (data (Wires n)) w gs) -
        evolution f) ≤ ENNReal.ofReal (1/8) →
      2^n ≤ (548+66*(n+1))*GateCount (reflectionCompile gs) := by
  obtain ⟨f,hf⟩ := hard n
  refine ⟨f,fun w gs hl he => ?_⟩
  obtain ⟨r,hr,u,hu⟩ := transfer w gs hl
  exact (hf _ _ u (by rw [hu]; exact he)).trans (Nat.mul_le_mul_left _ hr)

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
