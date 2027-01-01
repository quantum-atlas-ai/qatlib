/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Lists
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Sparse row and column slots

A single pair of slot numbers marks a partial matching. Unlike a
Hermitian edge coloring, this works directly for arbitrary complex
jump matrices, without first adjoining their adjoints.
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

/-- The two sparsity promises of Section 5. -/
def Sparse (d : ℕ) (A : Operator D) : Prop :=
  (∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ d) ∧
  (∀ j, (Finset.univ.filter fun i => A i j ≠ 0).card ≤ d)

/-- Assign a slot to each nonzero in its row and in its column. -/
structure Slots (d : ℕ) (A : Operator D) where
  /-- Number of an entry among the nonzero entries in that row. -/
  row : ∀ i, {j // A i j ≠ 0} ↪ Fin d
  /-- Number of an entry among the nonzero entries in that column. -/
  col : ∀ j, {i // A i j ≠ 0} ↪ Fin d

/-- A complete table of slot assignments exists under the two promises. -/
def slots (hs : Sparse d A) : Slots d A where
  row i := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_subtype,Fintype.card_fin] using hs.1 i))
  col j := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_subtype,Fintype.card_fin] using hs.2 j))

namespace Slots

variable (R : Slots d A)

/-- Entry of the matrix at a particular slot pair. -/
def piece (k : Fin d × Fin d) : Operator D :=
  Matrix.of fun i j => if h : A i j ≠ 0 then
    if (R.row i ⟨j,h⟩, R.col j ⟨i,h⟩) = k then A i j else 0 else 0

theorem support {k : Fin d × Fin d} {i j : Fin D} (h : R.piece k i j ≠ 0) :
    ∃ ha : A i j ≠ 0, (R.row i ⟨j,ha⟩,R.col j ⟨i,ha⟩) = k := by
  by_cases ha : A i j = 0
  · simp [piece,ha] at h
  · refine ⟨ha,?_⟩
    by_contra hk
    simp [piece,ha,hk] at h

theorem sum_piece : ∑ k, R.piece k = A := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : A i j = 0
  · simp [piece,h]
  · simp [piece,h]

theorem piece_bound (hb : ∀ i j, ‖A i j‖ ≤ M) (k : Fin d × Fin d) (i j : Fin D) :
    ‖R.piece k i j‖ ≤ M := by
  rw [piece,Matrix.of_apply]
  have hm := (norm_nonneg _).trans (hb i j)
  split_ifs <;> simp [hb,hm]

theorem piece_sparse (k : Fin d × Fin d) : Sparse 1 (R.piece k) := by
  constructor
  · intro i
    apply Finset.card_le_one.mpr
    intro j hj l hl
    obtain ⟨_,hj'⟩ := R.support (Finset.mem_filter.mp hj).2
    obtain ⟨_,hl'⟩ := R.support (Finset.mem_filter.mp hl).2
    exact congrArg Subtype.val ((R.row i).injective (congrArg Prod.fst (hj'.trans hl'.symm)))
  · intro j
    apply Finset.card_le_one.mpr
    intro i hi l hl
    obtain ⟨_,hi'⟩ := R.support (Finset.mem_filter.mp hi).2
    obtain ⟨_,hl'⟩ := R.support (Finset.mem_filter.mp hl).2
    exact congrArg Subtype.val ((R.col j).injective (congrArg Prod.snd (hi'.trans hl'.symm)))

end Slots

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
