/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Budget

@[expose] public section

/-!
# Symmetry of a gate with an untouched data wire

Toggling an idle data bit before and after an arbitrary gate leaves all
its entries unchanged, even if the two selected wires are entangled
with work registers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBound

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

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- Toggle one element of the occupied-position set. -/
def toggle (i : W) (x : Finset W) := if i ∈ x then x.erase i else insert i x

omit [Fintype W] in
theorem toggle_self (i : W) : Function.Involutive (toggle i) := by
  intro x
  by_cases hi : i ∈ x
  · simp [toggle,hi]
  · simp [toggle,hi]

/-- Toggle a data bit in the common computational basis numbering. -/
def flipIndex (i : W) (x : Fin (dim W)) := basis W (toggle i ((basis W).symm x))

theorem flip_self (i : W) : Function.Involutive (flipIndex i) := by
  intro x
  simp only [flipIndex,Equiv.symm_apply_apply,toggle_self i _,Equiv.apply_symm_apply]

/-- The involution on the whole work/data configuration. -/
def flipState (i : W) : Config W A ≃ Config W A :=
  let f := fun x : Config W A => (x.1,flipIndex i x.2)
  ⟨f,f,by intro x; simp [f,flip_self i _],by intro x; simp [f,flip_self i _]⟩

omit [Fintype A] in
theorem read_flip (i : W) (x : Config W A) (p : W ⊕ A) :
    read W A (flipState i x) p =
      if p = Sum.inl i then !(read W A x p) else read W A x p := by
  cases p with
  | inr => rfl
  | inl j =>
    by_cases hi : i ∈ (basis W).symm x.2 <;> by_cases hj : j = i <;>
      simp [GateBound.read,flipState,flipIndex,toggle,hi,hj]

omit [Fintype A] in
theorem unchanged_flip (u : Step W A) (i : W) (x y : Config W A) :
    unchanged u (flipState i x) (flipState i y) ↔ unchanged u x y := by
  have he (p : W ⊕ A) :
      read W A (flipState i x) p = read W A (flipState i y) p ↔
      read W A x p = read W A y p := by
    rw [read_flip,read_flip]
    split <;> simp
  exact ⟨fun h p a b => (he p).mp (h p a b),fun h p a b => (he p).mpr (h p a b)⟩

theorem place_flip (u : Step W A) (i : W) (hp : u.p ≠ .inl i) (hq : u.q ≠ .inl i)
    (x y : Config W A) :
    u.place (flipState i x) (flipState i y) = u.place x y := by
  rw [Step.place_entry,Step.place_entry,read_flip,read_flip,read_flip,read_flip,
    ite_eq_right hp,ite_eq_right hq,ite_eq_right hp,ite_eq_right hq]
  have he := (rest_iff u (flipState i x) (flipState i y)).trans
    ((unchanged_flip u i x y).trans (rest_iff u x y).symm)
  by_cases h : unchanged u x y
  · have hu := (rest_iff u x y).mpr h
    rw [ite_eq_left (he.mpr hu),ite_eq_left hu]
  · have hu := mt (rest_iff u x y).mp h
    rw [ite_eq_right (mt he.mp hu),ite_eq_right hu]

end Qatlib.Papers.LindbladSim16.MainResults.LocalBound
