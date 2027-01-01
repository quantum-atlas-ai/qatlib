/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ShortControl.Clean
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Selector

@[expose] public section

/-!
# An ordinary product unitary controlled by a computed signal
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortControl

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires
  (Moves source cellPrice Visible pad)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
  (Has constants equals)

variable {I J : Type} {b c n k g D m q r h : ℕ}

private def arrange (i : Fin b) (D : ℕ) :
    Rest i × (Bool × Fin D) ≃ Reg b × Fin D where
  toFun x := (joinBit i x.1 x.2.1,x.2.2)
  invFun y := (fun j => y.1 j,(y.1 i,y.2))
  left_inv := by
    rintro ⟨z,a,k⟩
    simp only [joinBit_at]
    congr 1
    funext j
    exact joinBit_other _ _ _ _ j.property
  right_inv := by
    rintro ⟨x,k⟩
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases h : j=i <;> simp [joinBit,h]

/-- A selection by a single bit may be routed to any wire of a
larger control, uniformly in all its spectator bits. -/
theorem routed (d : Fin D ≃ Reg n) (i : Fin b) (U : Bool → Operator D)
    (hu : Compiles (pair digit d.toEmbedding) (select U) g) :
    Compiles (pair (Function.Embedding.refl (Reg b)) d.toEmbedding)
      (select (fun x : Reg b => U (x i))) g := by
  refine hu.lift (arrange i D) (fun z => appendData (targetBit i z) n)
    (fun z => (target_place i z).append n) ?_ ?_
  · rintro z ⟨a,k⟩
    exact (appendData_pair (e:=digit) (d:=d.toEmbedding) (targetBit i z) a k).symm
  · rintro ⟨z,a,k⟩ ⟨w,c,l⟩
    have he : joinBit i z a = joinBit i w c ↔ z=w ∧ a=c := by
      constructor
      · intro h
        exact ⟨(joinBit_same i z w a c).mp (fun j _ => congrFun h j),
          by simpa only [joinBit_at] using congrFun h i⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [select,Matrix.of_apply,arrange,Equiv.coe_fn_mk,Matrix.kronecker_apply,
      Matrix.one_apply,joinBit_at,he]
    by_cases hz : z=w <;> simp [hz]

/-- One arbitrary phased product controlled by a signal already
present in the physical control code. -/
theorem visible [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {p : I → Bool}
    (hp : Visible e b p) (d : Fin D ≃ Reg n) (U : Operator D) (hu : IsString d U) :
    Compiles (pair e d.toEmbedding) (select (fun x => if p x then U else 1))
      (denseCost 1 + n*denseCost 2) := by
  obtain ⟨i,_,hi⟩ := hp
  let V := fun a : Bool => if a then U else 1
  have hv : ∀ a, IsString d (V a) := by
    intro a
    cases a
    · exact IsString.one d
    · exact hu
  have h := Addressed.restrict
    (routed d i V (select_terms d digit (by decide) V hv)) e
  simp only [V,hi] at h
  exact h

/-- Compute the test once, apply the controlled tensor product to
all data qubits and invert the test. Every auxiliary bit ends at zero. -/
theorem controlled [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {p : I → Bool}
    (hp : Has (source e) p k) (d : Fin D ≃ Reg n) (U : Operator D) (hu : IsString d U) :
    Compiles (pair (clean e k) d.toEmbedding) (select (fun x => if p x then U else 1))
      (2*(2+cellPrice*k)+(denseCost 1+n*denseCost 2)) := by
  obtain ⟨f,hf,hs⟩ := Wires.Net.execute hp
  have hm := spectator ((clean_to_pad e k).trans hf) d.toEmbedding
  exact hm.around (visible (hs p rfl) d U hu)

end Qatlib.Papers.LindbladSim16.MainResults.ShortControl
