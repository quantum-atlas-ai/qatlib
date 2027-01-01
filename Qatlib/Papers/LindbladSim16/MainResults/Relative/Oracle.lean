/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Concat

@[expose] public section

/-!
# One reversible query with distinct address and answer registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Relative

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

/-- An unknown instance ω affects the implementation solely through
this lookup map. The kind of access, address width and response width
are fixed for the whole family. -/
structure Device (Ω : Type) where
  /-- Known query selectors, such as row or column and slot index. -/
  Kind : Type
  /-- Number of address bits. -/
  width : ℕ
  /-- Number of bits in the complete reply, including validity. -/
  size : ℕ
  /-- Reply on a computational basis address. -/
  reply : Ω → Kind → Reg width → Reg size

/-- A single XOR oracle call placed on actual wires. -/
structure Call (Q : Device Ω) (n : ℕ) where
  /-- Fixed selector of the requested lookup. -/
  kind : Q.Kind
  /-- Address register. -/
  line : Fin Q.width ↪ Fin n
  /-- Destination register, accepting a nonzero starting value. -/
  target : Fin Q.size ↪ Fin n
  /-- No address wire is overwritten. -/
  separate : ∀ i j, line i ≠ target j

namespace Call

variable {Q : Device Ω} (p : Call Q n) (ω : Ω)

/-- The complete response is XORed into the target register. -/
def act (x : Reg n) : Reg n := fun i =>
  x i ^^ Function.extend p.target (Q.reply ω p.kind (fun j => x (p.line j)))
    (fun _ => false) i

theorem output (x : Reg n) (i : Fin Q.size) :
    p.act ω x (p.target i) = (x (p.target i) ^^ Q.reply ω p.kind (fun j => x (p.line j)) i) := by
  rw [act,p.target.injective.extend_apply]

theorem away (x : Reg n) {i : Fin n} (hi : ¬∃ j, p.target j = i) :
    p.act ω x i = x i := by
  rw [act,Function.extend_apply' _ _ _ hi,Bool.xor_false]

theorem input (x : Reg n) (i : Fin Q.width) : p.act ω x (p.line i) = x (p.line i) :=
  p.away ω x (fun ⟨j,hj⟩ => p.separate i j hj.symm)

theorem undo : Function.Involutive (p.act ω) := by
  intro x
  funext i
  by_cases h : ∃ j, p.target j = i
  · obtain ⟨j,rfl⟩ := h
    rw [output,output]
    simp only [input,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · rw [away _ _ _ h,away _ _ _ h]

theorem unitary : permMatrix (p.act ω) ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (p.undo ω)

end Call

end Qatlib.Papers.LindbladSim16.MainResults.Relative
