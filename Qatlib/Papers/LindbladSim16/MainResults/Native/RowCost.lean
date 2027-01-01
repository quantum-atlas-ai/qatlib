/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Mux

@[expose] public section

/-!
# Elementary gate counts for one complete row circuit and its inverse

The two exact preparation tables, a phase table, their placement and
the ordered single-bit product gates share the same physical registers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP


/-- Three address preparations including one inverse, the address
phase table, and one address-dependent operation per system bit. -/
def rowCost (n b : ℕ) := 4*denseCost b + n*denseCost (b+1)

variable (d : Fin D ≃ Reg n)
  {A : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  (e : J × A ↪ Reg b)

/-- Compile the same physical operation as the row LCU construction.
No oracle calls or additional work bits are used. -/
theorem compile_rows (hb : 0 < b) (R : Rows D J A)
    (hr : ∀ j a, IsString d (R.gate j a)) (hw : 0 < R.weight) (j₀ : J) (z : A) :
    Compiles (pair e d.toEmbedding) (R.circuit j₀ z) (rowCost n b) := by
  have hi := select_unitary (prep R z) (prep_unitary R z)
  have hf := nonnegativePrepare_unitary R.mu j₀ R.mu_nonneg (R.mu_sq hw)
  have h₁ := (dense e hb hi).left d.toEmbedding
  have h₂ := ((dense e hb hi).adjoint hi).left d.toEmbedding
  have h₃ := (dense e hb (Matrix.kronecker_mem_unitary hf
    (show (1 : Matrix A A ℂ) ∈ Matrix.unitaryGroup _ ℂ from one_mem _))).left d.toEmbedding
  have hs := select_terms d e hb (fun x : J × A => branchGate R x.1 x.2)
    (fun x => branch_string R d hr x.1 x.2)
  rw [row_control,mux]
  exact Compiles.increase _ (((h₂.mul hs).mul h₁).mul h₃) (by unfold rowCost; omega)

set_option synthInstance.maxSize 4096 in
/-- The original short-step row circuit of the simulation. The
hypotheses only concern the supplied rows before constructing Gram terms. -/
theorem compile_step (e : Option (Fin m) × Label m q ↪ Reg b) (hb : 0 < b)
    (L : Lists D m q) (h : ProductLists d L) {t : ℝ} (ht : 0 ≤ t) :
    Compiles (pair e d.toEmbedding) ((L.rows t).circuit none (zeroLabel m q))
      (rowCost n b) ∧
    Compiles (pair e d.toEmbedding) ((L.rows t).circuit none (zeroLabel m q))ᴴ
      (rowCost n b) := by
  have hc := compile_rows d e hb (L.rows t) h.gate (L.weight_pos ht) none (zeroLabel m q)
  exact ⟨hc,hc.adjoint ((L.rows t).circuit_unitary _ _ (L.weight_pos ht))⟩

end Qatlib.Papers.LindbladSim16.MainResults.Native
