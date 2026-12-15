/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Real Rayleigh witnesses for adversary matrices

A real symmetric matrix attains its Euclidean operator norm in absolute value on a real
unit eigenvector. For signed weights, the sign of the matrix can be chosen to attain the
norm as a Rayleigh quotient. For nonnegative weights, coordinatewise absolute values of
the vector give a nonnegative witness with Rayleigh quotient at least the norm. These
witnesses give the weights for translation averaging in [ChildsLee2008], §4.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace Qatlib.Concepts.AdversaryBounds.OptimizedAdv.RealRayleighWitness

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A real unit eigenvector of a symmetric matrix attains the absolute Rayleigh quotient
equal to the Euclidean operator norm. -/
private theorem exists_abs_rayleigh_witness (G : Matrix I I ℝ) (hG : G.IsHermitian) :
    ∃ v : I → ℝ, (∑ i, v i ^ 2) = 1 ∧ |∑ i, v i * (G *ᵥ v) i| = ‖G‖ := by
  have hdecomp : G =
      hG.eigenvectorUnitary.val * diagonal hG.eigenvalues * star hG.eigenvectorUnitary.val :=
    hG.spectral_theorem
  have hnorm : ‖G‖ = ‖hG.eigenvalues‖ := by
    conv_lhs => rw [hdecomp]
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  obtain ⟨k, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |hG.eigenvalues i|) Finset.univ_nonempty
  have hmaxnorm : |hG.eigenvalues k| = ‖G‖ := by
    rw [hnorm]
    apply le_antisymm
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm hG.eigenvalues k
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
      simpa only [Real.norm_eq_abs] using hmax i (Finset.mem_univ i)
  let w : EuclideanSpace ℝ I := hG.eigenvectorBasis k
  let v : I → ℝ := fun i => w i
  have hunit : (∑ i, v i ^ 2) = 1 := by
    have hw : ‖w‖ = 1 := hG.eigenvectorBasis.orthonormal.1 k
    simpa only [hw, one_pow] using (EuclideanSpace.real_norm_sq_eq w).symm
  have hev : G *ᵥ v = hG.eigenvalues k • v := hG.mulVec_eigenvectorBasis k
  have hq : ∑ i, v i * (G *ᵥ v) i = hG.eigenvalues k := by
    rw [hev]
    calc
      _ = hG.eigenvalues k * (∑ i, v i ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = hG.eigenvalues k := by rw [hunit, mul_one]
  exact ⟨v, hunit, hq ▸ hmaxnorm⟩

/-- For a real symmetric matrix, choosing the overall sign yields the original Euclidean
operator norm as a Rayleigh quotient on a real unit vector. -/
theorem exists_signed_rayleigh_witness (G : Matrix I I ℝ) (hG : G.IsHermitian) :
    ∃ (v : I → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∑ i, v i ^ 2) = 1 ∧
      (∑ i, v i * ((σ • G) *ᵥ v) i) = ‖G‖ := by
  obtain ⟨v, hunit, hq⟩ := exists_abs_rayleigh_witness G hG
  by_cases h : 0 ≤ ∑ i, v i * (G *ᵥ v) i
  · refine ⟨v, 1, Or.inl rfl, hunit, ?_⟩
    simpa only [one_smul, abs_of_nonneg h] using hq
  · refine ⟨v, -1, Or.inr rfl, hunit, ?_⟩
    rw [abs_of_neg (lt_of_not_ge h)] at hq
    simpa only [neg_smul, one_smul, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] using hq

/-- For a real symmetric nonnegative matrix, taking the absolute value of each coordinate
gives a nonnegative unit vector with Rayleigh quotient at least the operator norm. -/
theorem exists_nonneg_rayleigh_witness (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ G i j) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i ^ 2) = 1 ∧
      ‖G‖ ≤ ∑ i, v i * (G *ᵥ v) i := by
  obtain ⟨w, hunit, hq⟩ := exists_abs_rayleigh_witness G hG
  let v : I → ℝ := fun i => |w i|
  have hvunit : (∑ i, v i ^ 2) = 1 := by
    simpa only [v, sq_abs] using hunit
  refine ⟨v, fun i => abs_nonneg (w i), hvunit, ?_⟩
  rw [← hq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (w i))
  change |∑ j, G i j * w j| ≤ ∑ j, G i j * |w j|
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (hnonneg i j)]

end Qatlib.Concepts.AdversaryBounds.OptimizedAdv.RealRayleighWitness
