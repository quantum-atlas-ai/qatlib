/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Pad

@[expose] public section

/-!
# Writing computed signals into a contiguous output register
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

/-- Append the required logical data as a separate fixed-position block. -/
def record (e : I ↪ Reg b) (d : I → Reg c) : I ↪ Reg (b+c) where
  toFun x := (regAppendEquiv b c).symm (e x,d x)
  inj' := fun _ _ h => e.injective (congrArg Prod.fst ((regAppendEquiv b c).symm.injective h))

variable {e : I ↪ Reg b} {d : I → Reg c}

/-- Copy one available bit with exactly one CNOT. -/
theorem record_bit {a t : I → Reg c} (i : Fin c) (hi : ∀ x, a x i = false)
    (ht : ∀ x, t x = Function.update (a x) i (d x i)) (hv : Visible e b (fun x => d x i)) :
    Moves (record e a) (record e t) 1 := by
  obtain ⟨j,_,hj⟩ := hv
  let g : ReflectionGate (b+c) := .inr (j.castAdd c,Fin.natAdd b i)
  have hne : j.castAdd c ≠ Fin.natAdd b i := by simp [Fin.ext_iff]; omega
  have hg : reflectionGateLegal g := hne
  refine ⟨[g],by simpa [reflectionLegal] using hg,le_rfl,?_⟩
  ext y x
  rw [packed_column,reflectionProgramMatrix,reflectionProgramMatrix,Matrix.one_mul]
  let u := (regAppendEquiv b c).symm (e x,a x)
  have hc := applyGate_cnotGate_ket _ _ _ hne u
  unfold u at hc
  rw [suffix_read,hi,prefix_read,hj,Bool.false_xor] at hc
  have he : Function.update ((regAppendEquiv b c).symm (e x,a x)) (Fin.natAdd b i) (d x i) =
      (regAppendEquiv b c).symm (e x,t x) := by
    rw [ht]
    exact ((suffix_place c (e x)).update _ _ _).symm
  rw [he] at hc
  have hy := congrFun hc y
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] at hy
  exact hy

def restricted (d : I → Reg c) (s : Finset (Fin c)) (x : I) (i : Fin c) :=
  if i ∈ s then d x i else false

theorem record_set (hv : Shows e b (bits d)) (s : Finset (Fin c)) :
    Moves (record e (fun _ _ => false)) (record e (restricted d s)) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,show restricted d ∅ = fun _ _ => false by funext x i; simp [restricted]]
    exact Moves.self _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine ih.trans (record_bit (d:=d) i (by simp [restricted,hi]) ?_ (hv _ ⟨i,rfl⟩))
    intro x
    funext j
    by_cases he : j=i
    · subst j
      simp [restricted]
    · simp [restricted,he]

theorem record_all (hv : Shows e b (bits d)) :
    Moves (e.trans (prefixBits b (fun _ : Fin c => false))) (record e d) c := by
  have he := record_set hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,
    show restricted d Finset.univ = d by funext x i; simp [restricted]] at he
  exact he

end Qatlib.Papers.LindbladSim16.MainResults.Wires
