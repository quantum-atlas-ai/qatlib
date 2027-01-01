/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy.Embedding
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact decrease of the off-diagonal error in a two-sided Jacobi step
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
  (twoLevelMatrix twoLevel_pair_unitary)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
    {X Y : Matrix I I ℂ}

/-- The sum on the two pivot coordinates increases by exactly the
squared off-diagonal entries eliminated in the principal block. -/
theorem principal (h : i ≠ j) (L R : Matrix.unitaryGroup Bool ℂ) (X : Matrix I I ℂ)
    (he : Y = (embed h L).val * X * (embed h R).valᴴ)
    (h₁ : Y i j = 0) (h₂ : Y j i = 0) :
    ‖Y i i‖^2 + ‖Y j j‖^2 = ‖X i i‖^2 + ‖X j j‖^2 + ‖X i j‖^2 + ‖X j i‖^2 := by
  have hm : mass (block Y i j) = mass (block X i j) := by
    rw [he,right,left,invariant]
  rw [total,total] at hm
  simp [block,h₁,h₂] at hm
  linarith only [hm]

private theorem decompose (h : i ≠ j) (f : I → ℝ) :
    ∑ k, f k = (∑ k ∈ (univ.erase i).erase j, f k) + f j + f i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩),sum_erase_add _ _ (mem_univ i)]

/-- All diagonal contributions outside the active block cancel. -/
theorem loss (h : i ≠ j) (L R : Matrix.unitaryGroup Bool ℂ) (X : Matrix I I ℂ)
    (he : Y = (embed h L).val * X * (embed h R).valᴴ)
    (h₁ : Y i j = 0) (h₂ : Y j i = 0) :
    error Y + entry X i j ≤ error X := by
  have hm : mass Y = mass X := by rw [he,invariant]
  have hd := principal h L R X he h₁ h₂
  have hs := split X
  have ht := split Y
  rw [decompose h] at hs ht
  have hu : (∑ k ∈ (univ.erase i).erase j, ‖Y k k‖^2) =
      ∑ k ∈ (univ.erase i).erase j, ‖X k k‖^2 := by
    refine sum_congr rfl fun k hk => ?_
    rw [he,outside h L R X k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [entry,ite_eq_right h]
  linarith only [hm,hd,hs,ht,hu,sq_nonneg ‖X j i‖]

theorem decrease (h : i ≠ j) (X : Matrix I I ℂ) :
    let p := (JacobiBlock.pivot (block X i j)).value
    let Y := (embed h p.1).val * X * (embed h p.2).valᴴ
    error Y + entry X i j ≤ error X := by
  intro p Y
  have he : block Y i j = p.1.val * block X i j * p.2.valᴴ := by
    unfold Y
    rw [right,left]
  obtain ⟨h₁,h₂⟩ := JacobiBlock.pivot_correct (block X i j)
  apply loss h p.1 p.2 X rfl
  · change block Y i j false true = 0
    rw [he]
    exact h₂
  · change block Y i j true false = 0
    rw [he]
    exact h₁

end Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy
