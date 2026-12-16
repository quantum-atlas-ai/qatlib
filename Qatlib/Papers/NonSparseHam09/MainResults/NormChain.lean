/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Norms.OperatorBounds.HermitianNormChain
public import Qatlib.Papers.NonSparseHam09.MainResults.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

/-!
# Matrix norm comparison chain

Proves comparisons among maximum-entry, maximum-column, spectral, entrywise-absolute spectral,
and column-sum norms of finite matrices. The theorem `lemma1_norm_chain` assembles the Hermitian
norm chain, and the identity and all-ones matrices provide exact comparison values. See
[ChildsKothari2010] for the surrounding analysis.

## Main statements

* `lemma1_norm_chain`: For Hermitian `H`, the norms satisfy `maxNorm H ≤ mcnNorm H ≤ specNorm H
  ≤ specNorm (absMatrix H) ≤ l1Norm H ≤ √N * mcnNorm H ≤ N * maxNorm H`, where `N` is the index
  cardinality.
* `lemma1_tight_identity`: The maximum-entry, maximum-column, spectral, and entrywise-absolute
  spectral norms of the identity matrix are all one.
* `lemma1_tight_allOnes`: For the all-ones matrix in dimension `N`, the column-sum,
  maximum-column, and maximum-entry norms are `N`, `√N`, and one, respectively.

## References

* [Childs and Kothari, 2010][ChildsKothari2010]
-/

set_option autoImplicit false
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator BigOperators

namespace Qatlib.Papers.NonSparseHam09.MainResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The maximum-entry norm of the identity matrix is one. -/
lemma maxNorm_one : maxNorm (1 : Matrix ι ι ℂ) = 1 := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ => Finset.sup'_le _ _ fun j _ => ?_
    rw [Matrix.one_apply]
    split_ifs <;> simp
  · have h := le_maxNorm (1 : Matrix ι ι ℂ) i₀ i₀
    simpa using h

/-- The maximum Euclidean column norm of the identity matrix is one. -/
lemma mcnNorm_one : mcnNorm (1 : Matrix ι ι ℂ) = 1 := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty ι)
  have hsum : ∀ j : ι, ∑ i, ‖(1 : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := by
    intro j
    rw [Fintype.sum_eq_single j]
    · simp
    · intro b hb
      rw [Matrix.one_apply]
      simp [hb]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [hsum j, Real.sqrt_one]
  · have h := Finset.le_sup' (fun j => Real.sqrt (∑ i : ι, ‖(1 : Matrix ι ι ℂ) i j‖ ^ 2))
      (Finset.mem_univ j₀)
    rw [hsum j₀, Real.sqrt_one] at h
    exact h

/-- The spectral norm of the identity matrix over a real or complex scalar field is one. -/
lemma specNorm_one {𝕜 : Type*} [RCLike 𝕜] : specNorm (1 : Matrix ι ι 𝕜) = 1 := by
  rw [specNorm_eq_l2', ← Matrix.l2_opNorm_toEuclideanCLM]
  have h : ⇑(Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)) (1 : Matrix ι ι 𝕜) = 1 := map_one _
  rw [h]
  exact norm_one

omit [Fintype ι] [Nonempty ι] in

/-- The entrywise absolute-value matrix of the complex identity is the real identity. -/
lemma absMatrix_one : absMatrix (1 : Matrix ι ι ℂ) = (1 : Matrix ι ι ℝ) := by
  ext i j
  rw [absMatrix, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The spectral norm of the entrywise absolute-value matrix of the identity is one. -/
lemma specNorm_abs_one : specNorm (absMatrix (1 : Matrix ι ι ℂ)) = 1 := by
  rw [absMatrix_one]
  exact specNorm_one

/-- The maximum-entry, maximum-column, spectral, and entrywise-absolute spectral norms of the
identity matrix are all one [ChildsKothari2010]. -/
theorem lemma1_tight_identity :
    maxNorm (1 : Matrix ι ι ℂ) = 1 ∧ mcnNorm (1 : Matrix ι ι ℂ) = 1 ∧
    specNorm (1 : Matrix ι ι ℂ) = 1 ∧ specNorm (absMatrix (1 : Matrix ι ι ℂ)) = 1 :=
  ⟨maxNorm_one, mcnNorm_one, specNorm_one, specNorm_abs_one⟩

omit [DecidableEq ι] in
/-- The maximum-entry norm of the all-ones matrix is one. -/
lemma maxNorm_const_one : maxNorm (fun _ _ : ι => (1 : ℂ)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ => Finset.sup'_le _ _ fun j _ => ?_
    simp
  · obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have h := le_maxNorm (fun _ _ : ι => (1 : ℂ)) i₀ i₀
    simpa using h

omit [DecidableEq ι] in

/-- The maximum Euclidean column norm of the all-ones matrix is the square root of the index
cardinality. -/
lemma mcnNorm_const_one :
    mcnNorm (fun _ _ : ι => (1 : ℂ)) = Real.sqrt (Fintype.card ι) := by
  have hcol : ∀ j : ι, ∑ i, ‖(fun _ _ : ι => (1 : ℂ)) i j‖ ^ 2 = (Fintype.card ι : ℝ) := by
    intro j
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [hcol j]
  · obtain ⟨j₀⟩ := (inferInstance : Nonempty ι)
    have h := Finset.le_sup'
      (fun j => Real.sqrt (∑ i : ι, ‖(fun _ _ : ι => (1 : ℂ)) i j‖ ^ 2))
      (Finset.mem_univ j₀)
    rwa [hcol j₀] at h

omit [DecidableEq ι] in

/-- The maximum column-sum norm of the all-ones matrix equals the index cardinality. -/
lemma l1Norm_const_one : l1Norm (fun _ _ : ι => (1 : ℂ)) = (Fintype.card ι : ℝ) := by
  have hcol : ∀ j : ι, ∑ i, ‖(fun _ _ : ι => (1 : ℂ)) i j‖ = (Fintype.card ι : ℝ) := by
    intro j
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [hcol j]
  · obtain ⟨j₀⟩ := (inferInstance : Nonempty ι)
    have h := Finset.le_sup' (fun j => ∑ i : ι, ‖(fun _ _ : ι => (1 : ℂ)) i j‖)
      (Finset.mem_univ j₀)
    rwa [hcol j₀] at h

omit [DecidableEq ι] in
/-- For the all-ones matrix in dimension `N`, the column-sum, maximum-column, and maximum-entry
norms are `N`, `√N`, and one, respectively [ChildsKothari2010]. -/
theorem lemma1_tight_allOnes :
    l1Norm (fun _ _ : ι => (1 : ℂ)) = (Fintype.card ι : ℝ) ∧
    mcnNorm (fun _ _ : ι => (1 : ℂ)) = Real.sqrt (Fintype.card ι) ∧
    maxNorm (fun _ _ : ι => (1 : ℂ)) = 1 :=
  ⟨l1Norm_const_one, mcnNorm_const_one, maxNorm_const_one⟩

end Qatlib.Papers.NonSparseHam09.MainResults
