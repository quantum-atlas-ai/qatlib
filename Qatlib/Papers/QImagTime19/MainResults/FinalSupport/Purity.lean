/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SchmidtWeight

@[expose] public section

/-!
# Purity on a physical site and on an arbitrary cut

A site without a high-probability pure state contributes less than
one to the product purity. The opposite inequality for a separated
collection of sites will follow from the uniform Schmidt weight.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Purity

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment

variable {I : Type*} [Fintype I]

/-- The squared Frobenius norm. On density matrices this equals purity. -/
def mass (M : Matrix I I ℂ) : ℝ := ∑ x, ∑ y, ‖M x y‖ ^ 2

/-- Compute the squared norm using the row Gram matrix. -/
theorem gram (M : Matrix I I ℂ) : (M * Mᴴ).trace = (mass M : ℂ) := by
  simp only [mass,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_sum]

variable [DecidableEq I]

/-- The sum of squared eigenvalues is the purity. -/
theorem spectral {M : Matrix I I ℂ} (h : M.IsHermitian) :
    mass M = ∑ i, (h.eigenvalues i) ^ 2 := by
  let U := h.eigenvectorUnitary
  let D := Matrix.diagonal fun j => (h.eigenvalues j : ℂ)
  let F := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have hm : M = F D := h.spectral_theorem
  have ht (X : Matrix I I ℂ) : (F X).trace = X.trace := by
    change (U.val * X * star U.val).trace = _
    rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp U.property, Matrix.one_mul]
  apply Complex.ofReal_injective
  rw [← gram,h.eq]
  conv_lhs => rw [hm,← map_mul,ht]
  simp [D,Matrix.diagonal_mul_diagonal,Matrix.trace,pow_two,Complex.ofReal_sum]

/-- The expectation in a normalized eigenvector is the associated
eigenvalue, in the register convention of the paper. -/
theorem eigen_test {M : Matrix I I ℂ} (h : M.IsHermitian) (i : I) :
    ∃ u : State I, ‖u‖ = 1 ∧ (inner ℂ u (act M u)).re = h.eigenvalues i := by
  let u := h.eigenvectorBasis i
  have hu : ‖u‖ = 1 := h.eigenvectorBasis.norm_eq_one i
  have hm : act M u = (h.eigenvalues i : ℂ) • u := by
    apply (EuclideanSpace.equiv I ℂ).injective
    change M *ᵥ (h.eigenvectorBasis i).ofLp = _
    rw [h.mulVec_eigenvectorBasis]
    rfl
  refine ⟨u,hu,?_⟩
  rw [hm,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
  simp

/-- A uniform eigenvalue ceiling controls the purity of a trace-one
positive matrix. -/
theorem ceiling {M : Matrix I I ℂ} (hp : M.PosSemidef) (ht : M.trace = 1)
    {a : ℝ} (ha : ∀ i, hp.isHermitian.eigenvalues i ≤ a) : mass M ≤ a := by
  have he : ∑ i, hp.isHermitian.eigenvalues i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact hp.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht
  rw [spectral hp.isHermitian]
  calc
    _ ≤ ∑ i, a * hp.isHermitian.eigenvalues i :=
      Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (ha i) (hp.eigenvalues_nonneg i)
    _ = a := by rw [← Finset.mul_sum,he,mul_one]

variable {N d : ℕ} {ψ : State (Bits N)} {η C : ℝ}

/-- The physical one-qubit density is positive and has trace one. -/
theorem site (hψ : ‖ψ‖ = 1) (i : Fin N) :
    (qubit ψ i).PosSemidef ∧ (qubit ψ i).trace = 1 := by
  refine ⟨(SchmidtWeight.positive {i} ψ).submatrix _,?_⟩
  have ht : (LatticeSupport.marginal {i} ψ).trace = 1 := by
    rw [LatticeSupport.marginal_eq]
    exact trace_one _ hψ
  exact ((oneSite i).symm.sum_comp (fun x => LatticeSupport.marginal {i} ψ x x)).trans ht

/-- Every site failing the local test has purity at most 1−η. -/
theorem bad (hψ : ‖ψ‖ = 1) {i : Fin N} (hb : ¬ PureEnough η ψ i) :
    mass (qubit ψ i) ≤ 1 - η := by
  obtain ⟨hp,ht⟩ := site hψ i
  refine ceiling hp ht (fun j => ?_)
  obtain ⟨u,hu,he⟩ := eigen_test hp.isHermitian j
  exact le_of_not_gt fun h => hb ⟨u,hu,he.symm ▸ h.le⟩

/-- The uniform large Schmidt weight is a uniform purity floor. -/
theorem floor (hψ : ‖ψ‖ = 1) {p : Fin N ↪ (Fin d → ℤ)}
    (hc : CorrelationStep.Clustering p C ψ) (S : Finset (Fin N)) :
    1 - Real.exp (-1 / C) ≤ mass (LatticeSupport.marginal S ψ) := by
  obtain ⟨i,hi⟩ := SchmidtWeight.lower hψ hc S
  rw [spectral (SchmidtWeight.positive S ψ).isHermitian]
  exact hi.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Purity
