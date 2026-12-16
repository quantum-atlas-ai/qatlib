/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Norms.OperatorBounds.HermitianNormChain

@[expose] public section

/-!
# Sparse finite-element Gram matrix bound

Appendix B of [MontanaroPallister2016] uses a sparse mass matrix to
bound the norm of a finite-element function via its coefficient vector.
The matrix estimate below takes the discretized Hermiticity, sparsity and
entry bound as data.
-/

set_option autoImplicit false

open Matrix
open scoped Classical Matrix.Norms.L2Operator

namespace Qatlib.Papers.QuantumFEM15

open Qatlib.Papers.NonSparseHam09.MainResults

/-- A Hermitian finite-element mass matrix with at most `s` nonzeros in each
column and entries bounded in modulus by `M` has Euclidean operator norm
at most `s * M`. The bound applies to the matrix step in Appendix B. -/
theorem mass_matrix_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W : Matrix ι ι ℂ) (hW : W.IsHermitian) (s : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ j, (Finset.univ.filter (fun i => W i j ≠ 0)).card ≤ s)
    (hentry : ∀ i j, ‖W i j‖ ≤ M) :
    ‖W‖ ≤ (s : ℝ) * M := by
  have chain := lemma1_norm_chain W hW
  rw [← specNorm_eq_l2]
  refine chain.2.2.1.trans (chain.2.2.2.1.trans ?_)
  change (Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ i, ‖W i j‖)) ≤ _
  refine Finset.sup'_le _ _ fun j _ => ?_
  have hsum : (∑ i ∈ Finset.univ.filter (fun i => W i j ≠ 0), ‖W i j‖) = ∑ i, ‖W i j‖ :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
      have hz : W i j = 0 := by
        simpa using hi
      simp [hz]
  rw [← hsum]
  calc
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => W i j ≠ 0), M :=
      Finset.sum_le_sum fun i _ => hentry i j
    _ ≤ (s : ℝ) * M := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs j) hM

end Qatlib.Papers.QuantumFEM15
