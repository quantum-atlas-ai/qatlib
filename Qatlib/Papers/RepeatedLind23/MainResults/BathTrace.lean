/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionTrace

@[expose] public section

/-!
# The eigenvalue comparison in Appendix A

For a qubit bath the ordered-eigenvalue bound in Eq. (A15) follows
by taking the trace of the product of two positive semidefinite slacks.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open scoped MatrixOrder

/-- The lower of the two real eigenvalues. -/
def low {A : Operator 2} (h : A.IsHermitian) :=
  min (h.eigenvalues 0) (h.eigenvalues 1)

/-- The higher of the two real eigenvalues. -/
def high {A : Operator 2} (h : A.IsHermitian) :=
  max (h.eigenvalues 0) (h.eigenvalues 1)

private theorem trace_pair {A : Operator 2} (h : A.IsHermitian) :
    A.trace.re = low h + high h := by
  rw [low, high, min_add_max]
  have he : ((∑ i, h.eigenvalues i : ℝ) : ℂ) = A.trace := h.sum_eigenvalues_eq_trace
  rw [← he, Complex.ofReal_re, Fin.sum_univ_two]

private theorem lower_le {A : Operator 2} (h : A.IsHermitian) :
    low h • (1 : Operator 2) ≤ A := by
  apply (Matrix.PosSemidef.smul_one_le_of_eigenvalues_iff h _).mp
  intro i
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem le_upper {A : Operator 2} (h : A.IsHermitian) :
    A ≤ high h • (1 : Operator 2) := by
  apply (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff h _).mp
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem positive_trace {A B : Operator 2} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ (A * B).trace := by
  obtain ⟨W,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact ((Matrix.nonneg_iff_posSemidef.mp hb).mul_mul_conjTranspose_same W).trace_nonneg

theorem ordered_bound {A B : Operator 2} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).trace.re ≤ low ha * low hb + high ha * high hb := by
  have hs := positive_trace (sub_nonneg.mpr (lower_le ha)) (sub_nonneg.mpr (le_upper hb))
  have hr := (Complex.nonneg_iff.mp hs).1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at hr
  rw [trace_pair ha, trace_pair hb] at hr
  norm_num at hr
  linarith

theorem ordered_density_bound {A B : Operator 2} (ha : A.PosSemidef)
    (hb : IsDensityOperator B) :
    ‖(A * B).trace‖ ≤ low ha.isHermitian * low hb.1.isHermitian +
      high ha.isHermitian * high hb.1.isHermitian ∧
    low ha.isHermitian * low hb.1.isHermitian +
      high ha.isHermitian * high hb.1.isHermitian ≤ ‖A‖ := by
  have hpos := Complex.nonneg_iff.mp (positive_trace ha.nonneg hb.1.nonneg)
  have he : (A * B).trace = ((A * B).trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hpos.2.symm
  constructor
  · rw [he, Complex.norm_of_nonneg hpos.1]
    exact ordered_bound ha.isHermitian hb.1.isHermitian
  · have hl (i : Fin 2) : ha.isHermitian.eigenvalues i ≤ ‖A‖ := by
      have hr := spectrum.norm_le_norm_of_mem (ha.isHermitian.eigenvalues_mem_spectrum_real i)
      exact le_trans (le_abs_self _) (Real.norm_eq_abs _ ▸ hr)
    have h1 : low ha.isHermitian ≤ ‖A‖ := le_trans (min_le_left _ _) (hl 0)
    have h2 : high ha.isHermitian ≤ ‖A‖ := max_le (hl 0) (hl 1)
    have h3 : 0 ≤ low hb.1.isHermitian := le_min (hb.1.eigenvalues_nonneg 0)
      (hb.1.eigenvalues_nonneg 1)
    have h4 : 0 ≤ high hb.1.isHermitian := (hb.1.eigenvalues_nonneg 0).trans (le_max_left _ _)
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 h3)
      (mul_le_mul_of_nonneg_right h2 h4)).trans ?_
    rw [← mul_add, ← trace_pair, hb.2, Complex.one_re, mul_one]

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
