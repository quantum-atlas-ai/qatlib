/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Record

@[expose] public section

/-!
# Addressing both orders of two equal-sized work registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (prefixBits suffix prefix_read suffix_read prefix_place suffix_place)

/-- Relabel register coordinates. This only changes the wire
numbers used when compiling a program. -/
def permute (w : Equiv.Perm (Fin n)) : Reg n ↪ Reg n :=
  (Equiv.arrowCongr w (Equiv.refl Bool)).toEmbedding

theorem relabel (w : Equiv.Perm (Fin n)) : Placement w.toEmbedding (permute w) := by
  constructor
  · intro x i
    change x (w.symm (w i)) = x i
    rw [w.symm_apply_apply]
  · intro x i b
    funext j
    obtain ⟨j,rfl⟩ := w.surjective j
    change Function.update x i b (w.symm (w j)) =
      Function.update (fun u => x (w.symm u)) (w i) b (w j)
    simp [Function.update_apply]

/-- Interchange the location of the input and output registers. -/
def mirror (n : ℕ) : Equiv.Perm (Fin (n+n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin n)).trans finSumFinEquiv)

theorem mirror_left (i : Fin n) : mirror n (Fin.natAdd n i) = i.castAdd n := by
  change mirror n (finSumFinEquiv (.inr i)) = _
  simp only [mirror,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem mirror_right (i : Fin n) : mirror n (i.castAdd n) = Fin.natAdd n i := by
  change mirror n (finSumFinEquiv (.inl i)) = _
  simp only [mirror,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem mirror_pair (x y : Reg n) :
    permute (mirror n) ((regAppendEquiv n n).symm (x,y)) =
      (regAppendEquiv n n).symm (y,x) := by
  funext i
  obtain ⟨i,rfl⟩ := (mirror n).surjective i
  rw [show mirror n i = (mirror n).toEmbedding i from rfl,(relabel _).read]
  change _ = (regAppendEquiv n n).symm (y,x) (mirror n i)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [mirror_right,prefix_read,suffix_read]
  · rw [mirror_left,prefix_read,suffix_read]

/-- The second block is a full-size zero register. -/
def park (e : Ω → I ↪ Reg n) :=
  record e (fun _ (_ : Fin n) => false)

/-- The two blocks now hold the respective data labels. -/
def joined (e f : Ω → I ↪ Reg n) :=
  record e (fun x => f x.1 x.2)

theorem mirror_joined (e f : Ω → I ↪ Reg n) (ω : Ω) :
    (joined e f ω).trans (permute (mirror n)) = joined f e ω := by
  ext x : 1
  exact mirror_pair (e ω x) (f ω x)

/-- Readdress every instruction consistently, including each query. -/
theorem reversed (h : Moves Q (park e) (joined e f) g) :
    Moves Q (fun ω => (park e ω).trans (permute (mirror n))) (joined f e) g := by
  have ht := h.routed (P:=fun _ => permute (mirror n)) (fun _ => relabel _)
  simpa only [mirror_joined] using ht

end Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation
