/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Slots

@[expose] public section

/-!
# Completing a one-sparse support to a permutation

Extension acts only on unused rows and columns. The completion may use
the entire input table and carries no promise of local oracle access.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

theorem row_unique (h : Sparse 1 A) {i j k : Fin D} (hj : A i j ≠ 0)
    (hk : A i k ≠ 0) : j = k :=
  Finset.card_le_one.mp (h.1 i) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩) k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)

theorem column_unique (h : Sparse 1 A) {i j k : Fin D} (hi : A i j ≠ 0)
    (hk : A k j ≠ 0) : i = k :=
  Finset.card_le_one.mp (h.2 j) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)

/-- Choose a bijection extending the occupied row-to-column pairs. -/
theorem completion (h : Sparse 1 A) :
    ∃ e : Equiv.Perm (Fin D), ∀ i j, A i j ≠ 0 → e i = j := by
  classical
  let R : Fin D → Prop := fun i => ∃ j, A i j ≠ 0
  let C : Fin D → Prop := fun j => ∃ i, A i j ≠ 0
  let r : Subtype R → Subtype C := fun x => ⟨x.2.choose, x.1,x.2.choose_spec⟩
  let c : Subtype C → Subtype R := fun x => ⟨x.2.choose, x.1,x.2.choose_spec⟩
  have hr (i : Subtype R) : A i (r i) ≠ 0 := i.2.choose_spec
  have hc (j : Subtype C) : A (c j) j ≠ 0 := j.2.choose_spec
  let e : Subtype R ≃ Subtype C :=
    ⟨r,c,fun x => Subtype.ext (column_unique h (hc (r x)) (hr x)),
      fun y => Subtype.ext (row_unique h (hr (c y)) (hc y))⟩
  refine ⟨e.extendSubtype,?_⟩
  intro i j hij
  have hi : R i := ⟨j,hij⟩
  rw [e.extendSubtype_apply_of_mem i hi]
  exact row_unique h (hr ⟨i,hi⟩) hij

/-- A permutation of basis labels followed by a row-dependent phase. -/
def matrix (e : Equiv.Perm (Fin D)) (p : Fin D → ℂ) : Operator D :=
  Matrix.of fun i j => if e i = j then p i else 0

theorem matrix_sparse (e : Equiv.Perm (Fin D)) (p : Fin D → ℂ) :
    Sparse 1 (matrix e p) := by
  have hs : ∀ i j, matrix e p i j ≠ 0 → e i = j := by
    intro i j h
    by_contra h'
    simp [matrix,h'] at h
  constructor
  · intro i
    apply Finset.card_le_one.mpr
    intro j hj l hl
    exact (hs i j (Finset.mem_filter.mp hj).2).symm.trans (hs i l (Finset.mem_filter.mp hl).2)
  · intro j
    apply Finset.card_le_one.mpr
    intro i hi l hl
    exact e.injective ((hs i j (Finset.mem_filter.mp hi).2).trans
      (hs l j (Finset.mem_filter.mp hl).2).symm)

theorem matrix_unitary (e : Equiv.Perm (Fin D)) (p : Fin D → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    matrix e p ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change _ * (matrix e p)ᴴ = 1
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · by_cases h : i = j
    · subst j
      simp [matrix,Complex.mul_conj,Complex.normSq_eq_norm_sq,hp]
    · simp [matrix,h,Ne.symm h]
  · intro k _ hk
    simp [matrix,Ne.symm hk]
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
