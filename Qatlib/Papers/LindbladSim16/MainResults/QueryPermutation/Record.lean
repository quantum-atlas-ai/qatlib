/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Execute

@[expose] public section

/-!
# Output registers for uniform query circuits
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

variable {d : Ω × I → Reg c}

/-- A spectator register may be correlated with both the input
and the unknown device. Its position is always fixed. -/
def record (e : Ω → I ↪ Reg n) (d : Ω × I → Reg c) (ω : Ω) :=
  Wires.record (e ω) (fun x => d (ω,x))

/-- One common CNOT copies the computed bit into a fresh output wire. -/
theorem record_bit {a t : Ω × I → Reg c} (i : Fin c) (hi : ∀ x, a x i = false)
    (ht : ∀ x, t x = Function.update (a x) i (d x i)) (hv : Seen e n (fun x => d x i)) :
    Moves Q (record e a) (record e t) 1 := by
  obtain ⟨j,_,hj⟩ := hv
  let g : ReflectionGate (n+c) := .inr (j.castAdd c,Fin.natAdd n i)
  have hne : j.castAdd c ≠ Fin.natAdd n i := by simp [Fin.ext_iff]; omega
  have hg : reflectionGateLegal g := hne
  refine ⟨Relative.native Q [g],Relative.native_legal (by simpa [reflectionLegal] using hg),
    le_rfl,fun ω => ?_⟩
  rw [Relative.native_run]
  ext y x
  rw [Native.packed_column,reflectionProgramMatrix,reflectionProgramMatrix,Matrix.one_mul]
  let u := (regAppendEquiv n c).symm (e ω x,a (ω,x))
  have hc := applyGate_cnotGate_ket _ _ _ hne u
  unfold u at hc
  rw [suffix_read,hi,prefix_read,hj,Bool.false_xor] at hc
  have he : Function.update ((regAppendEquiv n c).symm (e ω x,a (ω,x)))
        (Fin.natAdd n i) (d (ω,x) i) = (regAppendEquiv n c).symm (e ω x,t (ω,x)) := by
    rw [ht]
    exact ((suffix_place c (e ω x)).update _ _ _).symm
  rw [he] at hc
  have hy := congrFun hc y
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] at hy
  exact hy

theorem record_set (Q : Device Ω) (hv : Shows e n (bits d)) (s : Finset (Fin c)) :
    Moves Q (record e (fun _ _ => false)) (record e (Wires.restricted d s)) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,show Wires.restricted d ∅ =
      fun _ _ => false by funext x i; simp [Wires.restricted]]
    exact Moves.self _ _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine ih.trans (record_bit (d:=d) i (by simp [Wires.restricted,hi]) ?_ (hv _ ⟨i,rfl⟩))
    intro x
    funext j
    by_cases he : j=i
    · subst j
      simp [Wires.restricted]
    · simp [Wires.restricted,he]

/-- A shared output of c bits costs c CNOTs, even in superposition. -/
theorem record_all (Q : Device Ω) (hv : Shows e n (bits d)) :
    Moves Q (record e (fun _ _ => false)) (record e d) c := by
  have he := record_set Q hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,
    show Wires.restricted d Finset.univ = d by funext x i; simp [Wires.restricted]] at he
  exact he

end Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation
