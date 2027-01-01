/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Invariance

@[expose] public section

/-!
# Reducing a clean workspace to touched wires

The support is computed from the actual ordered pairs. Injecting this
support into two fresh names per gate preserves the full channel.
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

/-- The work labels used by a single gate address. -/
def work : W ⊕ A → Finset A
  | .inl _ => ∅
  | .inr a => {a}

/-- Work register actually touched by the program. -/
def touched (u : Program W A g) :=
  Finset.univ.biUnion (fun i => work (u i).p ∪ work (u i).q)

omit [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W] in
theorem work_size (i : W ⊕ A) : (work i).card ≤ 1 := by
  cases i <;> simp [work]

omit [Fintype A] [Fintype W] [DecidableEq W] in
theorem touched_size (u : Program W A g) : (touched u).card ≤ 2*g := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin g, 2 := by
      refine Finset.sum_le_sum fun i _ => (Finset.card_union_le _ _).trans ?_
      exact Nat.add_le_add (work_size _) (work_size _)
    _ = _ := by simp [mul_comm]

/-- Include the touched register into the original one. -/
def includeWork (S : Finset A) : (↥S) ↪ A := ⟨Subtype.val,Subtype.val_injective⟩

/-- Restrict an address known to use only work labels in S. -/
def trim (S : Finset A) (j : W ⊕ A) (h : work j ⊆ S) : W ⊕ (↥S) :=
  match j with
  | .inl w => .inl w
  | .inr a => .inr ⟨a,h (Finset.mem_singleton_self a)⟩

omit [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W] in
theorem trim_eq (S : Finset A) (j : W ⊕ A) (h : work j ⊆ S) :
    address W (includeWork S) (trim S j h) = j := by
  cases j <;> rfl

omit [Fintype A] [Fintype W] [DecidableEq W] in
theorem smaller (u : Program W A g) :
    ∃ v : Program W (↥(touched u)) g, enlarge v (includeWork (touched u)) = u := by
  have hs (i : Fin g) : work (u i).p ∪ work (u i).q ⊆ touched u :=
    Finset.subset_biUnion_of_mem (fun i => work (u i).p ∪ work (u i).q) (Finset.mem_univ i)
  have hp (i : Fin g) : work (u i).p ⊆ touched u := Finset.subset_union_left.trans (hs i)
  have hq (i : Fin g) : work (u i).q ⊆ touched u := Finset.subset_union_right.trans (hs i)
  let p (i : Fin g) := trim (touched u) (u i).p (hp i)
  let q (i : Fin g) := trim (touched u) (u i).q (hq i)
  have hd (i : Fin g) : p i ≠ q i := by
    intro he
    have hh := congrArg (address W (includeWork (touched u))) he
    unfold p q at hh
    rw [trim_eq,trim_eq] at hh
    exact (u i).diff hh
  refine ⟨fun i => ⟨p i,q i,hd i,(u i).gate,(u i).legal⟩,?_⟩
  funext i
  simp [enlarge,Step.move,p,q,trim_eq]

/-- At most 2k clean work wires suffice for any circuit of length g≤k. -/
theorem compact {k : ℕ} (u : Program W A g) (hg : g ≤ k) :
    ∃ v : Program W (Fin (2*k)) g, (realize u).map = (realize v).map := by
  obtain ⟨v,hv⟩ := smaller u
  have hc : Fintype.card (↥(touched u)) ≤ Fintype.card (Fin (2*k)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (touched_size u).trans (Nat.mul_le_mul_left 2 hg)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨enlarge v e,?_⟩
  have he := map_enlarge (includeWork (touched u)) v
  rw [hv] at he
  exact he.symm.trans (map_enlarge e v)

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
