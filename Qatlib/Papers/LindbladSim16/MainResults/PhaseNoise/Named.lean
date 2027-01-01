/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Array

@[expose] public section

/-!
# Indexing independent small tables without copying their wires
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

namespace Law

variable (J : Type) [Fintype J]

/-- Fix the same order on the table inputs and on the physical registers. -/
def order (I : Type) : (J → I) ≃ (Fin (Fintype.card J) → I) :=
  Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl I)

def array (e : I ↪ Reg b) :=
  (order J I).toEmbedding.trans (Native.many e (Fintype.card J))

theorem array_read (e : I ↪ Reg b) (j : J) :
    Proposal.Reads (array J e) e (fun x => x j) := by
  obtain ⟨w,hw⟩ := Proposal.Reads.at_index e (Fintype.equivFin J j)
  refine ⟨w,fun x i => ?_⟩
  change Native.many e _ (order J I x) (w i) = _
  rw [hw]
  have he : order J I x (Fintype.equivFin J j) = x j := by simp [order]
  exact congrArg (fun u => e u i) he

variable {J} [DecidableEq J] [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {z : I}

theorem prepare_array {μ : J → Law I} (h : ∀ j, Prepared (μ j) e z g) :
    Prepared (bundle μ) (array J e) (fun _ => z) (Fintype.card J*g) := by
  let r := order J I
  let f := Fintype.equivFin J
  have ht := table (μ:=fun i => μ (f.symm i)) (fun i => h (f.symm i))
  have hm (x : J → I) : (bundle μ).mass x =
      (bundle (fun i => μ (f.symm i))).mass (r x) :=
    (f.symm.prod_comp (fun j => (μ j).mass (x j))).symm
  exact ht.rename r (fun _ => rfl) hm

end Law

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
