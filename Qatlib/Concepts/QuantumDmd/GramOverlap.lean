/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Snapshot Gram marginals

A tagged snapshot state has two orthogonal discarded labels. Its first branch records
the snapshot matrix and its second branch uses the conjugated, exchanged entries.
Tracing out the discarded register yields both Gram matrices with the same trace.
For the real snapshots in [Xue et al.](https://doi.org/10.34133/icomputing.0045),
Fig. 2 and Eqs. (22)–(23), exchanging the registers suffices because conjugation
fixes the entries. With a positive
maximum column mass as the rotation bound, a uniform trial has success
probability at least the reciprocal of the number of columns. A second positive
column suffices for strictness.
-/

@[expose] public section

namespace Qatlib.Concepts.QuantumDmd

open Matrix
open scoped BigOperators ComplexOrder

variable {I J K : Type*}

/-- A two-branch joint amplitude with an orthogonal discarded tag for each branch. -/
def taggedSnapshot (X : Matrix I J ℂ) : Matrix (I ⊕ J) (J ⊕ I) ℂ :=
  fun
  | .inl i, .inl j => X i j
  | .inr j, .inr i => star (X i j)
  | _, _ => 0

/-- The unnormalized state on the retained register after tracing out the tagged register. -/
noncomputable def snapshotMarginal [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  taggedSnapshot X * (taggedSnapshot X)ᴴ

/-- The two trace blocks are the row and column Grams, with zero cross-tag coherences. -/
theorem snapshot_marginal_blocks [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    snapshotMarginal X = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  ext i j
  cases i <;> cases j <;>
    simp [snapshotMarginal, taggedSnapshot, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type]

/-- The retained state is positive semidefinite because it is a partial trace of a pure
joint amplitude. -/
theorem snapshot_marginal_positive [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    (snapshotMarginal X).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Both Gram blocks have the same trace, so their total trace is twice either trace. -/
theorem snapshot_marginal_trace [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    Matrix.trace (snapshotMarginal X) = 2 * Matrix.trace (X * Xᴴ) := by
  rw [snapshot_marginal_blocks]
  simpa [Matrix.trace, Fintype.sum_sum_type, two_mul] using
    congrArg (fun t : ℂ => (X * Xᴴ).trace + t) (Matrix.trace_mul_comm Xᴴ X)

/-- Normalize the retained state by its total mass. -/
noncomputable def snapshotGramState [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  (Matrix.trace (snapshotMarginal X))⁻¹ • snapshotMarginal X

/-- The normalized state is the normalized block Gram with weight one half for each block. -/
theorem snapshot_gram_state_blocks [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    snapshotGramState X =
      (2 * Matrix.trace (X * Xᴴ))⁻¹ • Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  unfold snapshotGramState
  rw [snapshot_marginal_trace, snapshot_marginal_blocks]

/-- Scaling by the inverse trace preserves positive semidefiniteness. -/
theorem snapshot_gram_state_positive [Fintype I] [Fintype J] (X : Matrix I J ℂ) :
    (snapshotGramState X).PosSemidef := by
  have h := snapshot_marginal_positive X
  exact h.smul (inv_nonneg.mpr h.trace_nonneg)

/-- A nonzero snapshot matrix gives a unit-trace Gram state. -/
theorem snapshot_gram_state_trace_one [Fintype I] [Fintype J] (X : Matrix I J ℂ)
    (hX : X ≠ 0) : Matrix.trace (snapshotGramState X) = 1 := by
  have h : (X * Xᴴ).trace ≠ 0 := mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hX
  rw [snapshotGramState, Matrix.trace_smul, smul_eq_mul, snapshot_marginal_trace]
  exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) h)

/-- The cross-Gram entry is the sesquilinear overlap of a column from each snapshot family. -/
theorem cross_gram_column_overlap [Fintype I] (X : Matrix I J ℂ) (Y : Matrix I K ℂ)
    (j : J) (k : K) : (Xᴴ * Y) j k = ∑ i, star (X i j) * Y i k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The squared Euclidean norm of one snapshot column. -/
noncomputable def snapshotColumnMass [Fintype I] (X : Matrix I J ℂ) (j : J) : ℝ :=
  ∑ i, Complex.normSq (X i j)

/-- Average accepted mass when the column label is uniform and the accepted scaling divides
each column norm by the square root of the supplied mass bound. -/
noncomputable def uniformColumnTrialMass [Fintype I] [Fintype J]
    (X : Matrix I J ℂ) (bound : ℝ) : ℝ :=
  (∑ j, snapshotColumnMass X j) / ((Fintype.card J : ℝ) * bound)

/-- Using a nonzero maximum column mass, at least one label contributes at its full
uniform mass. If every column is below the bound, the total mass is at most one. -/
theorem uniform_column_trial_bounds [Fintype I] [Fintype J]
    (X : Matrix I J ℂ) (j₀ : J) (hpos : 0 < snapshotColumnMass X j₀)
    (hmax : ∀ j, snapshotColumnMass X j ≤ snapshotColumnMass X j₀) :
    1 / (Fintype.card J : ℝ) ≤ uniformColumnTrialMass X (snapshotColumnMass X j₀) ∧
    uniformColumnTrialMass X (snapshotColumnMass X j₀) ≤ 1 := by
  classical
  have : Nonempty J := ⟨j₀⟩
  have hcard : (0 : ℝ) < Fintype.card J := by positivity
  have hden := mul_pos hcard hpos
  unfold uniformColumnTrialMass
  constructor
  · have hone : (1 / (Fintype.card J : ℝ)) = snapshotColumnMass X j₀ /
        ((Fintype.card J : ℝ) * snapshotColumnMass X j₀) := by field_simp
    rw [hone]
    apply div_le_div_of_nonneg_right _ hden.le
    exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ =>
      Complex.normSq_nonneg (X i j))) (Finset.mem_univ j₀)
  · apply (div_le_one hden).mpr
    simpa using (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hmax j))

/-- A second positive column gives a strict improvement over the one-column probability. -/
theorem uniform_column_trial_strict [Fintype I] [Fintype J]
    (X : Matrix I J ℂ) (j₀ j₁ : J) (hne : j₁ ≠ j₀)
    (h₀ : 0 < snapshotColumnMass X j₀) (h₁ : 0 < snapshotColumnMass X j₁) :
    1 / (Fintype.card J : ℝ) < uniformColumnTrialMass X (snapshotColumnMass X j₀) := by
  classical
  have : Nonempty J := ⟨j₀⟩
  have hc : (0 : ℝ) < Fintype.card J := by positivity
  have hone : (1 / (Fintype.card J : ℝ)) = snapshotColumnMass X j₀ /
      ((Fintype.card J : ℝ) * snapshotColumnMass X j₀) := by field_simp
  rw [uniformColumnTrialMass, hone]
  apply div_lt_div_of_pos_right _ (mul_pos hc h₀)
  have hh (j : J) : (if j = j₀ then snapshotColumnMass X j₀ else 0) ≤ snapshotColumnMass X j := by
    split_ifs with hj
    · rw [hj]
    · exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (X i j)
  have hl : (if j₁ = j₀ then snapshotColumnMass X j₀ else 0) < snapshotColumnMass X j₁ := by
    simpa [hne] using h₁
  simpa using Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hh j)
    ⟨j₁, Finset.mem_univ j₁, hl⟩

end Qatlib.Concepts.QuantumDmd
