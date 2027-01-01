/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiScore.Upper

@[expose] public section

/-!
# Restore both basis changes in the selected local unitary
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiScore

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry)
open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration (Frame Represents)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I]
  {i j : I} {X Y : Matrix I I ℂ} {F : Frame I} {η : ℝ}

/-- Exact real score in the transformed coordinates. The right
basis change acts on the left of the comparison unitary. -/
theorem change_score (X : Matrix I I ℂ) (L R V : Matrix.unitaryGroup I ℂ) :
    ((R*V*star L).val * (L.val * X * R.valᴴ)).trace.re = (V.val * X).trace.re := by
  have hl : L.valᴴ * L.val = 1 := Unitary.star_mul_self_of_mem L.property
  have hr : R.valᴴ * R.val = 1 := Unitary.star_mul_self_of_mem R.property
  change (R.val * V.val * L.valᴴ * (L.val * X * R.valᴴ)).trace.re = _
  have he : R.val * V.val * L.valᴴ * (L.val * X * R.valᴴ) =
      R.val * (V.val * X * R.valᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc L.valᴴ,hl,Matrix.one_mul]
  rw [he,Matrix.trace_mul_comm,Matrix.mul_assoc,hr,Matrix.mul_one]

theorem restore (hf : Represents X F) (P : Matrix.unitaryGroup I ℂ)
    (hu : Near F.current P η) : Near X (star F.right * P * F.left) η := by
  intro V
  have h := hu (F.right * V * star F.left)
  have he : F.right * (star F.right * P * F.left) * star F.left = P := by
    apply Subtype.ext
    change F.right.val * (F.right.valᴴ * P.val * F.left.val) * F.left.valᴴ = P.val
    have hr : F.right.val * F.right.valᴴ = 1 := Unitary.mul_star_self_of_mem F.right.property
    have hl : F.left.val * F.left.valᴴ = 1 := Unitary.mul_star_self_of_mem F.left.property
    simp only [Matrix.mul_assoc]
    rw [hl,Matrix.mul_one,←Matrix.mul_assoc,hr,Matrix.one_mul]
  have h' := change_score X F.left F.right (star F.right * P * F.left)
  rw [he] at h'
  rw [hf,change_score,h'] at h
  exact h

end Qatlib.Papers.QImagTime19.MainResults.JacobiScore
