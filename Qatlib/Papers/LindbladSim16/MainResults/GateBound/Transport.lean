/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Relabel

@[expose] public section

/-!
# Gate action under clean workspace injections

An embedded pair gate agrees on the smaller basis. It has no entries
from that basis into a state with an occupied unused wire.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def unchanged (u : Step W A) (x y : Config W A) : Prop :=
  ∀ i, i ≠ u.p → i ≠ u.q → read W A x i = read W A y i

omit [Fintype A] [DecidableEq A] in
theorem rest_iff (u : Step W A) (x y : Config W A) :
    (fun i : Rest u.p u.q => read W A x i) =
      (fun i : Rest u.p u.q => read W A y i) ↔ unchanged u x y :=
  ⟨fun he i hp hq => congrFun he ⟨i,hp,hq⟩,
    fun hh => funext fun i => hh i.val i.property.1 i.property.2⟩

omit [Fintype W] [Fintype A] [Fintype B] [DecidableEq W] [DecidableEq A] [DecidableEq B] in
theorem outside_address (e : A ↪ B) {b : B} (hb : b ∉ Set.range e) (i : W ⊕ A) :
    Sum.inr b ≠ address W e i := by
  cases i with
  | inl => exact Sum.inr_ne_inl
  | inr a => exact fun he => hb ⟨a,Sum.inr.inj he.symm⟩

omit [Fintype B] [DecidableEq A] in
theorem unchanged_move (u : Step W A) (e : A ↪ B) (x y : Config W A) :
    unchanged (u.move e) (extend e x) (extend e y) ↔ unchanged u x y := by
  constructor
  · intro he i hp hq
    rw [← read_extend e x i,← read_extend e y i]
    exact he _ ((address W e).injective.ne hp) ((address W e).injective.ne hq)
  · intro he i hp hq
    by_cases hi : i ∈ Set.range (address W e)
    · obtain ⟨j,rfl⟩ := hi
      rw [read_extend,read_extend]
      exact he _ (fun h => hp (congrArg _ h)) (fun h => hq (congrArg _ h))
    · cases i with
      | inl w => exact False.elim (hi ⟨.inl w,rfl⟩)
      | inr b =>
        have hb : b ∉ Set.range e := by
          rintro ⟨a,rfl⟩
          exact hi ⟨.inr a,rfl⟩
        exact (fill_off e x.1 b hb).trans (fill_off e y.1 b hb).symm

theorem place_move (u : Step W A) (e : A ↪ B) (x y : Config W A) :
    (u.move e).place (extend e x) (extend e y) = u.place x y := by
  rw [Step.place_entry,Step.place_entry]
  have he := (rest_iff (u.move e) (extend e x) (extend e y)).trans
    ((unchanged_move u e x y).trans (rest_iff u x y).symm)
  by_cases h : unchanged u x y
  · have hu := (rest_iff u x y).mpr h
    rw [ite_eq_left (he.mpr hu),ite_eq_left hu]
    simp only [Step.move,read_extend]
  · have hu := mt (rest_iff u x y).mp h
    rw [ite_eq_right (mt he.mp hu),ite_eq_right hu,mul_zero,mul_zero]

omit [DecidableEq A] in
theorem place_off (u : Step W A) (e : A ↪ B) {x : Config W B}
    (hx : x ∉ Set.range (extend (W := W) e)) (y : Config W A) :
    (u.move e).place x (extend e y) = 0 := by
  obtain ⟨b,hb,h⟩ := missing e x hx
  have hd : ¬unchanged (u.move e) x (extend e y) := by
    intro he
    have hs := he (.inr b) (outside_address e hb _) (outside_address e hb _)
    change x.1 b = fill e y.1 b at hs
    rw [h,fill_off e y.1 b hb] at hs
    contradiction
  rw [Step.place_entry,ite_eq_right (mt (rest_iff _ _ _).mp hd),mul_zero]

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
