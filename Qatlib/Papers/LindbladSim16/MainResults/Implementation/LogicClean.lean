/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LogicRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A compiled isometry on the prescribed columns with a fixed work prefix

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults.Wires
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
open scoped Classical
variable {I J : Type} {A B : Signals I} {n p a b k : ℕ}
open Matrix
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
variable {c D g : ℕ}


namespace TableLogic

/-- Only the second work bit is initially true. The other work bits are false. -/
def work (k : ℕ) : Unit ↪ Reg (2+k) :=
  ⟨fun _ => (regAppendEquiv 2 k).symm (![false,true],fun _ => false),
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- The Boolean-register placement agrees pointwise with the compiler layout. -/
theorem model_code (d : Fin D ≃ Reg n) (k : ℕ) (i : Fin D) :
    pair (work k) d.toEmbedding ((),i) =
      byWire (order 2 n k) (pad d.toEmbedding k i) :=
  (change_order ![false,true] (d i) (fun _ : Fin k => false)).symm

/-- Wires are relabeled once for all truth tables of the specified size. -/
theorem place_table (d : Fin D ≃ Reg n) {U : Operator D}
    (h : Compiles (pad d.toEmbedding k) U g) :
    Compiles (pair (work k) d.toEmbedding) (select fun _ : Unit => U) g := by
  have hp := Wires.place h (placed (order 2 n k))
  let p : Fin D ≃ Unit × Fin D :=
    ⟨fun i => ((),i),Prod.snd,fun _ => rfl,fun z => by cases z; rfl⟩
  exact hp.relabel p (model_code d k) (fun i j => by simp [p,select])

/-- The data action of the selected single block is exactly U. -/
theorem single_block (U : Operator D) :
    slice (select (fun _ : Unit => U) * encodingFiber (I:=Fin D) ()) () = U := by
  ext i j
  rw [slice,Decomposition.fiber_action]
  simp [select]

/-- Compile a single unitary action in the ordinary circuit model with a
zero-initialized workspace and no query gate. -/
theorem clean (d : Fin D ≃ Reg n) {U : Operator D} (T : Module.End ℂ (Operator D))
    (ht : ∀ X, T X = U * X * Uᴴ) (h : Compiles (pad d.toEmbedding k) U g) :
    Realized d (2+k) T (2+k+g) := by
  have he : discard (select (fun _ : Unit => U) * encodingFiber (I:=Fin D) ()) = T := by
    apply LinearMap.ext
    intro X
    simp only [Circuit.discard,MatrixMap.of_kraus,
      LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_unique]
    rw [ht]
    change slice (select (fun _ : Unit => U) * encodingFiber (I:=Fin D) ()) () *
      X * (slice (select (fun _ : Unit => U) * encodingFiber (I:=Fin D) ()) ())ᴴ = _
    rw [single_block]
  rw [←he]
  exact realize_code d (work k) (place_table d h) ()

end TableLogic

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
