/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Copy

@[expose] public section

/-!
# One elementary sign gate on any computed Boolean signal
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Wires

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native

variable {I J K : Type} {a b c g h k n s t : ℕ}

variable {e : I ↪ Reg b} {p : I → Bool}

theorem Visible.record (hp : Visible e b p) (d : I → Reg c) :
    Visible (Wires.record e d) (b+c) p := by
  obtain ⟨i,_,hi⟩ := hp
  exact ⟨i.castAdd c,(i.castAdd c).isLt,fun x => (prefix_read _ _ _).trans (hi x)⟩

theorem Visible.sign_gate [Fintype I] [DecidableEq I] (hp : Visible e b p) :
    Compiles e (Native.mark p) 1 := by
  obtain ⟨i,_,hi⟩ := hp
  let Z := Matrix.diagonal Native.sign
  let g : ReflectionGate b := .inl (i,Z)
  have hg : reflectionGateLegal g :=
    diagonal_unit _ (fun a => by cases a <;> simp [Native.sign])
  refine ⟨[g],by simpa [reflectionLegal] using hg,le_rfl,?_⟩
  ext y x
  rw [packed_column,reflectionProgramMatrix,reflectionProgramMatrix,Matrix.one_mul,
    Native.mark,Matrix.mul_diagonal,pack_apply]
  change wireGate b i Z y (e x) = _
  rw [wireGate_apply]
  by_cases h : y = e x
  · subst y
    simp [Z,hi]
  · rw [ite_eq_right h,zero_mul]
    split
    next he =>
      exact Matrix.diagonal_apply_ne _ (fun h' => h (funext fun j => by
        by_cases hj : j=i
        · subst j; exact h'
        · exact he j hj))
    · rfl

open scoped Classical

theorem Net.sign_gate [Fintype I] [DecidableEq I] {ok : I → Prop}
    (hn : Net (source e) {fun x => decide (ok x)} k) :
    Compiles (pad e k) (Rejection.flip ok) (2*(cellPrice*k)+1) := by
  obtain ⟨f,hf,hs⟩ := hn.execute
  exact hf.around (hs _ rfl).sign_gate

end Qatlib.Papers.LindbladSim16.MainResults.Wires
