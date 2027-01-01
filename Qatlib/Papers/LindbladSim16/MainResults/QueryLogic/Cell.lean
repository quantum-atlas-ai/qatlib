/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Visible

@[expose] public section

/-!
# Writing a Boolean function by a fixed legal gate list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryLogic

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

/-- The chosen gate list is independent of every oracle reply,
including replies inspected earlier in the computation. -/
theorem write (Q : Device Ω) (ha : 2 ≤ a) (hb : a < n) (he : Clean e a)
    (hp : Seen e a p) (hq : Seen e a q) (F : Bool → Bool → Bool) :
    ∃ f, Moves Q e f cellPrice ∧ Keep e f a ∧ Clean f (a+1) ∧
      ∀ ω x, f ω x ⟨a,hb⟩ = F (p (ω,x)) (q (ω,x)) := by
  obtain ⟨i,j,hi,hj,hij,G,hG⟩ := pair_signals ha hb.le hp hq F
  let t : Fin n := ⟨a,hb⟩
  let f := fun ω => Wires.write (e ω) t (he ω _ le_rfl)
    (fun x => F (p (ω,x)) (q (ω,x)))
  obtain ⟨l,hl,hg,h⟩ := Wires.three i j t hij
    (fun h => hi.ne (congrArg Fin.val h)) (fun h => hj.ne (congrArg Fin.val h)) G
  refine ⟨f,⟨Relative.native Q l,Relative.native_legal hl,
    by simpa [Relative.native] using hg,fun ω => ?_⟩,?_,?_,?_⟩
  · rw [Relative.native_run]
    ext y x
    rw [Native.packed_column,Native.pack_apply]
    have hx := h (e ω x)
    rw [he ω _ le_rfl,Bool.false_xor,←hG] at hx
    have hy := congrFun hx y
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] at hy
    exact hy
  · intro u hu ω x
    exact Function.update_of_ne (show u ≠ t from fun h => hu.ne (congrArg Fin.val h)) _ _
  · intro ω u hu x
    have hne : u ≠ t := by unfold t at *; intro h; subst u; simp at hu
    exact (Function.update_of_ne hne _ _).trans (he ω u (by omega) x)
  · exact fun _ _ => Function.update_self _ _ _

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
