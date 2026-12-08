/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
import QuantumInfo.Channels.Dual

@[expose] public section

/-!
# Trace pairing with a real Hermitian contraction

For a finite square matrix over `ℝ` whose Euclidean operator norm is at most one, Hermiticity
bounds its trace pairing against any positive semidefinite matrix by the trace of that weight.
-/

set_option autoImplicit false

open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Qatlib.Foundations.SdpDuality.ConeSeparation

/-- A real Hermitian contraction has trace pairing of magnitude at most the trace of any
positive semidefinite weight. The norm is the Euclidean operator norm. -/
theorem abs_trace_mul_le_of_opNorm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℝ) (hH : H.IsHermitian) (hHnorm : ‖H‖ ≤ 1) (hX : X.PosSemidef) :
    |(H * X).trace| ≤ X.trace := by
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ H) : |x| ≤ 1 := by
    have hnorm := quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ H hx)
    simpa only [Real.norm_eq_abs] using hnorm.trans hHnorm
  have hlo : -(1 : Matrix n n ℝ) ≤ H := by
    simpa only [map_neg, map_one] using
      algebraMap_le_of_le_spectrum (fun x hx => (abs_le.mp (hspec x hx)).1) hH.isSelfAdjoint
  have hhi : H ≤ (1 : Matrix n n ℝ) := by
    simpa only [map_one] using
      le_algebraMap_of_spectrum_le (fun x hx => (abs_le.mp (hspec x hx)).2) hH.isSelfAdjoint
  have hloTrace := (Matrix.le_iff.mp hlo).trace_mul_nonneg hX
  have hhiTrace := (Matrix.le_iff.mp hhi).trace_mul_nonneg hX
  refine abs_le.mpr ⟨sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · simpa only [sub_mul, neg_mul, one_mul, Matrix.trace_sub, Matrix.trace_neg] using hloTrace
  · simpa only [sub_mul, one_mul, Matrix.trace_sub] using hhiTrace

end Qatlib.Foundations.SdpDuality.ConeSeparation
