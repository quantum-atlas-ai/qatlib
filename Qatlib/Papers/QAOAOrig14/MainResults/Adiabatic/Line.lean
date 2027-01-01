/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.UniformGap
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Positive

import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# The affine interpolation and its two endpoints

Use complex Hilbert-space operators for the evolution and the maximum
principle, retaining the concrete matrices for implementation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

open Matrix
open scoped ContDiff

/-- The normalized linear run from the initial generator A to the
final generator B. -/
def line (A B : E →L[ℂ] E) (s : ℝ) := (1-s) • A + s • B

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- Smoothness holds on the full real line. -/
theorem smooth_line (A B : E →L[ℂ] E) : ContDiff ℝ ∞ (line A B) := by
  unfold line
  fun_prop

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- The interpolation begins at A and ends at B. -/
theorem endpoints (A B : E →L[ℂ] E) : line A B 0 = A ∧ line A B 1 = B := by
  simp [line]

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- Real interpolation preserves self-adjointness. -/
theorem line_self [CompleteSpace E] {A B : E →L[ℂ] E}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (s : ℝ) :
    IsSelfAdjoint (line A B s) := by
  simp [line,IsSelfAdjoint,show star A = A from ha,show star B = B from hb]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operator attached to a Hermitian matrix is self-adjoint. -/
theorem self_op {A : Matrix ι ι ℂ} (ha : Aᴴ = A) : IsSelfAdjoint (op A) := by
  unfold op
  rw [IsSelfAdjoint,← map_star,Matrix.star_eq_conjTranspose,ha]

/-- The operator representation respects real scalar multiplication. -/
theorem real_op (s : ℝ) (A : Matrix ι ι ℂ) : op (s • A) = s • op A := by
  unfold op
  rw [← Complex.coe_smul,map_smul]
  ext x i
  simp [Complex.real_smul]

/-- The operator interpolation is exactly the affine matrix path. -/
theorem line_op (A B : Matrix ι ι ℂ) (s : ℝ) :
    line (op A) (op B) s = op ((1-s) • A + s • B) := by
  unfold line
  rw [← real_op,← real_op]
  exact (map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)) _ _).symm

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
