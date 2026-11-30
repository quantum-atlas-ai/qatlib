/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QuantumDmd.GramOverlap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Concepts.QuantumDmd
open Matrix
open scoped ComplexOrder

example (X : Matrix (Fin 2) (Fin 3) ℂ) (i : Fin 2) (j : Fin 3) :
    snapshotMarginal X (Sum.inl i) (Sum.inr j) = 0 := by
  rw [snapshot_marginal_blocks]
  rfl

example (X : Matrix (Fin 2) (Fin 3) ℂ) (hX : X ≠ 0) :
    (snapshotGramState X).PosSemidef ∧ (snapshotGramState X).trace = 1 :=
  ⟨snapshot_gram_state_positive X, snapshot_gram_state_trace_one X hX⟩

private noncomputable def complexRow : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ j => if j = 0 then Complex.I else 1

example : snapshotMarginal complexRow (Sum.inr 0) (Sum.inr 1) = -Complex.I := by
  rw [snapshot_marginal_blocks]
  change (complexRowᴴ * complexRow) 0 1 = _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, complexRow]

private noncomputable def twoColumns : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ j => if j = 0 then 1 else ((1 / 2 : ℝ) : ℂ)

example : (1 / 2 : ℝ) ≤ uniformColumnTrialMass twoColumns 1 ∧
    uniformColumnTrialMass twoColumns 1 ≤ 1 ∧
    (1 / 2 : ℝ) < uniformColumnTrialMass twoColumns 1 ∧
    uniformColumnTrialMass twoColumns 1 = 5 / 8 := by
  have hfirst : snapshotColumnMass twoColumns 0 = 1 := by
    norm_num [snapshotColumnMass, twoColumns, ← Complex.sq_norm, Complex.norm_real]
  have hsecond : snapshotColumnMass twoColumns 1 = 1 / 4 := by
    norm_num [snapshotColumnMass, twoColumns, ← Complex.sq_norm, Complex.norm_real]
  have hmax (j : Fin 2) : snapshotColumnMass twoColumns j ≤ snapshotColumnMass twoColumns 0 := by
    fin_cases j <;> norm_num [hfirst, hsecond]
  have hpos : 0 < snapshotColumnMass twoColumns 0 := by rw [hfirst]; norm_num
  have hbounds := uniform_column_trial_bounds twoColumns 0 hpos hmax
  have hstrict := uniform_column_trial_strict twoColumns 0 1 (by decide) hpos (by rw [hsecond]; norm_num)
  rw [hfirst] at hbounds hstrict
  refine ⟨?_, hbounds.2, ?_, ?_⟩
  · convert hbounds.1 using 1
    norm_num
  · convert hstrict using 1
    norm_num
  · unfold uniformColumnTrialMass
    rw [Fin.sum_univ_two, hfirst, hsecond]
    norm_num

private def oneNonzeroColumn : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ j => if j = 0 then 1 else 0

example : uniformColumnTrialMass oneNonzeroColumn 1 = (1 / 2 : ℝ) := by
  unfold uniformColumnTrialMass
  rw [Fin.sum_univ_two]
  norm_num [snapshotColumnMass, oneNonzeroColumn]
