/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.OperatorParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entry and spectral norm promises for both Hermitian parts

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m : ℕ} {A B C : Operator D} {M γ : ℝ}


namespace HermitianParts

/-- Both components preserve a common absolute entry bound. -/
theorem entries (hb : ∀ i j, ‖A i j‖ ≤ M) (i j : Fin D) :
    ‖first A i j‖ ≤ M ∧ ‖second A i j‖ ≤ M := by
  have ht : ‖Aᴴ i j‖ ≤ M := by simpa [Matrix.conjTranspose_apply] using hb j i
  have ha : ‖A i j + Aᴴ i j‖ ≤ M+M := (norm_add_le _ _).trans (add_le_add (hb i j) ht)
  have hs : ‖A i j - Aᴴ i j‖ ≤ M+M := (norm_sub_le _ _).trans (add_le_add (hb i j) ht)
  rw [first,second,Matrix.smul_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    norm_smul,norm_smul]
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num,
    show ‖(-Complex.I/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  constructor <;> linarith

/-- This decomposition also preserves a public spectral norm bound. -/
theorem norms (A : Operator D) : ‖first A‖ ≤ ‖A‖ ∧ ‖second A‖ ≤ ‖A‖ := by
  have ha := norm_add_le A Aᴴ
  have hs := norm_sub_le A Aᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at ha hs
  rw [first,second,norm_smul,norm_smul]
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num,
    show ‖(-Complex.I/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  constructor <;> linarith

/-- An exact equal-weight representation of each indicated component in the
original dimension. This uses the full table, with no resource assertion on lookup. -/
theorem representation (hs : Sparse d A) (hb : ∀ i j, ‖A i j‖ ≤ M) (hg : 0 < γ)
    (hm : 0 < M) (r : Bool) :
    ∃ U : Fin (count (2*d) γ M) → Operator D,
      (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (U j)) ∧
      ∑ j, (γ:ℂ) • U j = if r then second A else first A := by
  cases r
  · exact equal_weight (sparse hs).1 hg hm fun i j => (entries hb i j).1
  · exact equal_weight (sparse hs).2 hg hm fun i j => (entries hb i j).2

end HermitianParts

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
