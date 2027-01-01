/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Program

@[expose] public section

/-!
# Relabeling a circuit into a larger clean workspace

An injected work label keeps its original bit. All remaining bits are
initialized at zero. The data numbering is unchanged.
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

/-- Act identically on data addresses and inject each work address. -/
def address (W : Type) (e : A ↪ B) : (W ⊕ A) ↪ (W ⊕ B) :=
  (Function.Embedding.refl W).sumMap e

/-- Use the original local matrix on relabeled addresses. -/
def Step.move (u : Step W A) (e : A ↪ B) : Step W B :=
  ⟨address W e u.p,address W e u.q,(address W e).injective.ne u.diff,u.gate,u.legal⟩

/-- Reinitialize the unused part of an enlarged work register at zero. -/
def fill (e : A ↪ B) (x : A → Bool) (b : B) : Bool :=
  decide (∃ i, e i = b ∧ x i = true)

omit [Fintype B] [DecidableEq A] in
theorem fill_on (e : A ↪ B) (x : A → Bool) (a : A) : fill e x (e a) = x a := by
  simp [fill]

omit [Fintype B] [DecidableEq A] in
theorem fill_off (e : A ↪ B) (x : A → Bool) (b : B) (h : b ∉ Set.range e) :
    fill e x b = false := by
  simp only [fill,decide_eq_false_iff_not]
  rintro ⟨a,ha,-⟩
  exact h ⟨a,ha⟩

omit [Fintype B] [DecidableEq A] in
theorem fill_injective (e : A ↪ B) : Function.Injective (fill e) := by
  intro x y h
  funext i
  exact (fill_on e x i).symm.trans ((congrFun h (e i)).trans (fill_on e y i))

omit [Fintype B] [DecidableEq A] in
theorem fill_blank (e : A ↪ B) : fill e (blank A) = blank B := by
  funext b
  simp [fill,blank]

/-- The embedding of full basis states corresponding to extra zero work bits. -/
def extend (e : A ↪ B) (x : Config W A) : Config W B := (fill e x.1,x.2)

omit [Fintype B] [DecidableEq A] [DecidableEq W] in
theorem extend_injective (e : A ↪ B) : Function.Injective (extend (W := W) e) := by
  intro x y h
  have hs := congrArg Prod.snd h
  have hf := congrArg Prod.fst h
  exact Prod.ext (fill_injective e hf) hs

omit [Fintype B] [DecidableEq A] in
theorem read_extend (e : A ↪ B) (x : Config W A) (i : W ⊕ A) :
    read W B (extend e x) (address W e i) = read W A x i := by
  cases i with
  | inl => rfl
  | inr a => exact fill_on e x.1 a

omit [Fintype B] [DecidableEq A] [DecidableEq W] in
theorem missing (e : A ↪ B) (x : Config W B) (h : x ∉ Set.range (extend (W := W) e)) :
    ∃ b, b ∉ Set.range e ∧ x.1 b = true := by
  by_contra! he
  apply h
  refine ⟨(x.1 ∘ e,x.2),Prod.ext ?_ rfl⟩
  funext b
  change fill e (x.1 ∘ e) b = x.1 b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hb
    exact fill_on _ _ _
  · rw [fill_off _ _ _ hb]
    simpa using (he b hb).symm

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
