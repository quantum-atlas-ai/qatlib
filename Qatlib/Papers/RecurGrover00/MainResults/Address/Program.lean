/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Address.Labels

@[expose] public section

/-!
# Analysis in block coordinates without a marked-set preprocessing gate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Address

open Word
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Matrix

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
/-- Basis preparation moves with the input address. -/
theorem basis (e : X ≃ Y) (s : X) : relabelState e (Ket s) = Ket (e s) := by
  funext i
  simp [relabelState,Ket,e.symm_apply_eq]

omit [Fintype X] [Fintype Y] in
/-- The distinguished address follows the relabeling, independently of marking. -/
theorem signed (e : X ≃ Y) (s : X) (β : ℝ) :
    relabelGate e (zeroPhase s β) = zeroPhase (e s) β := by
  ext i j
  simp [relabelGate,zeroPhase,diagonal_apply,e.symm_apply_eq]

omit [Fintype X] [Fintype Y] in
/-- Changing notation preserves the complete list of gates and queries. -/
theorem word (e : X ≃ Y) (B A : Matrix X X ℂ) (s : X) (β : ℝ) (t : ℕ) :
    relabelCircuit e (program B A s β t) =
      program (relabelGate e B) (relabelGate e A) (e s) β t := by
  have h : relabelGate e Aᴴ = (relabelGate e A)ᴴ := rfl
  rw [program,relabelCircuit_gate,(relabelCircuit_composition_laws e _ [] t).2]
  simp only [iteration,relabelCircuit_query,relabelCircuit_gate,h,signed,relabelCircuit_nil,program]

/-- Read the physical output on the original labels. Only the oracle and the
acceptance event on the left depend on the unknown set. -/
theorem measurement (A B : Matrix X X ℂ) (hA : A ∈ unitaryGroup X ℂ)
    (s j : X) (S : Finset X) (β γ : ℝ) (t : ℕ) :
    MeasureProb (Run (oracle S γ) (program B A s β t) (Ket j)) S =
      generalizedSuccess β γ (relabelState (layout S) (ApplyGate A (Ket s)))
        (relabelState (layout S) (ApplyGate B (Ket j))) t := by
  let e := layout S
  have h := (run_relabelCircuit_readout (layout S) (oracle S γ)
    (program B A s β t) (Ket j) S).2
  rw [query,word,basis,event] at h
  have hu := (relabelGate_mem_unitaryGroup e A).mpr hA
  rw [← h,← applyGate_relabelGate,← applyGate_relabelGate,basis,basis]
  exact (measured _ hu (e s) β γ (relabelGate e B) (e j) t).2

end Qatlib.Papers.RecurGrover00.MainResults.Address
