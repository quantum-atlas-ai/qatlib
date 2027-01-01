/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Toggle

@[expose] public section

/-!
# A data wire that no gate can touch

For fewer than half as many gates as data wires, an unused data wire
exists. Every Kraus block of the resulting channel commutes with the
bit flip on that wire.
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

/-- Neither coordinate selected by any gate is the data bit i. -/
def Idle (u : Program W A g) (i : W) :=
  ∀ j, (u j).p ≠ .inl i ∧ (u j).q ≠ .inl i

omit [Fintype A] [DecidableEq W] [DecidableEq A] in
theorem idle_exists (u : Program W A g) (h : 2*g < Fintype.card W) :
    ∃ i, Idle u i := by
  classical
  let P := Finset.univ.image (fun j => (u j).p)
  let Q := Finset.univ.image (fun j => (u j).q)
  by_contra! hn
  have hi : Function.Injective (Sum.inl : W → W ⊕ A) := Sum.inl_injective
  have hu : Finset.univ.image (Sum.inl : W → W ⊕ A) ⊆ P ∪ Q := by
    intro i he
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp he
    have h₀ := hn j
    unfold Idle at h₀
    push Not at h₀
    obtain ⟨k,hk⟩ := h₀
    by_cases hp : (u k).p = .inl j
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk hp⟩)
  have hc := ((Finset.card_le_card hu).trans (Finset.card_union_le P Q)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,← two_mul] at hc
  exact (not_lt_of_ge hc) h

theorem matrix_flip (u : Program W A g) {i : W} (hi : Idle u i) (x y : Config W A) :
    matrix u (flipState i x) (flipState i y) = matrix u x y := by
  induction g generalizing x y with
  | zero => simp [matrix,Matrix.one_apply]
  | succ g ih =>
    let v := fun j : Fin g => u j.succ
    have hv : Idle v i := fun j => hi j.succ
    change ((u 0).place * matrix v) (flipState i x) (flipState i y) =
      ((u 0).place * matrix v) x y
    rw [Matrix.mul_apply,Matrix.mul_apply,← (flipState (A := A) i).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [place_flip _ _ (hi 0).1 (hi 0).2,ih v hv]

theorem block_flip (u : Program W A g) {i : W} (hi : Idle u i) (a : A → Bool)
    (x y : Fin (dim W)) :
    slice (clean u) a (flipIndex i x) (flipIndex i y) = slice (clean u) a x y := by
  change clean u (a,flipIndex i x) (flipIndex i y) = clean u (a,x) y
  rw [clean_entry,clean_entry]
  exact matrix_flip u hi (a,x) (GateBound.blank A,y)

end Qatlib.Papers.LindbladSim16.MainResults.LocalBound
