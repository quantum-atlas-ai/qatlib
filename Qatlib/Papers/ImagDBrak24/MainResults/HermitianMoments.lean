/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.BracketBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy moments without a supplied eigenbasis

Lemmas 7–10 of [GluzaEtAl2024ImagDBrak] concern Hermitian matrices.
The second-moment bound uses the Euclidean operator norm of the supplied
matrix. Variance is computed from the input Hamiltonian and agrees with
the weighted spectral expression in its orthonormal eigenbasis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H A : Matrix ι ι ℂ} {ψ : ι → ℂ}

/-- Energy variance in the original basis, using the square of the mean
energy as in Theorem 1. -/
def matrixVariance (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (expVal (H * H) ψ).re - (expVal H ψ).re^2

omit [DecidableEq ι] in
private theorem expectation_im (hH : H.IsHermitian) (x : ι → ℂ) : (expVal H x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star x ⬝ᵥ H *ᵥ x) = star x ⬝ᵥ H *ᵥ x
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]

private theorem expectation_norm_le (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖expVal A x‖ ≤ normSq x * ‖A‖ := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (A *ᵥ x)
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  have hn : ‖u‖^2 = normSq x := by
    simp [EuclideanSpace.norm_sq_eq, u, normSq, Complex.normSq_eq_norm_sq]
  calc
    ‖expVal A x‖ ≤ ‖u‖ * ‖v‖ := h
    _ ≤ ‖u‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left
      (Matrix.l2_opNorm_mulVec A u) (norm_nonneg _)
    _ = normSq x * ‖A‖ := by rw [← hn]; ring

/-- Lemma 7 with both matrices given in an arbitrary basis. The two
expectations are real. This also handles `H φ = 0` and unnormalized vectors. -/
theorem lemma7_hermitian (hH : H.IsHermitian) (hA : A.IsHermitian) (φ : ι → ℂ) :
    expVal (H * A * H) φ ≤ expVal (H * H) φ * (‖A‖ : ℂ) := by
  have hmove (y : ι → ℂ) : vdot φ (H *ᵥ y) = vdot (H *ᵥ φ) y := by
    change star φ ⬝ᵥ H *ᵥ y = star (H *ᵥ φ) ⬝ᵥ y
    rw [Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
  have hleft : expVal (H * A * H) φ = expVal A (H *ᵥ φ) := by
    rw [expVal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmove]
    rfl
  have hright : expVal (H * H) φ = (normSq (H *ᵥ φ) : ℂ) := by
    rw [expVal, ← Matrix.mulVec_mulVec, hmove, vdot_self]
  rw [hleft, hright, ← Complex.ofReal_mul, Complex.le_def, Complex.ofReal_re,
    Complex.ofReal_im]
  exact ⟨(Complex.re_le_norm _).trans (expectation_norm_le A _), expectation_im hA _⟩

open scoped Matrix.Norms.Frobenius in
private theorem mulVec_hs_bound (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ hsNorm A * ‖WithLp.toLp 2 x‖ := by
  have h := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit x)
  have he : A * Matrix.replicateCol Unit x = Matrix.replicateCol Unit (A *ᵥ x) := rfl
  rwa [he, Matrix.frobenius_norm_replicateCol, Matrix.frobenius_norm_replicateCol,
    ← hsNorm_eq_frobenius] at h

/-- The ℓ² operator norm of any supplied matrix is at most its Hilbert–Schmidt norm. -/
theorem opNorm_le_hsNorm (A : Matrix ι ι ℂ) : ‖A‖ ≤ hsNorm A := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u =>
    mulVec_hs_bound A u.ofLp

/-- Every raw energy moment is a weighted spectral sum in the actual
orthonormal eigenbasis. This includes the zeroth moment of a vector of
arbitrary norm. -/
theorem hermitian_moment (hH : H.IsHermitian) (ψ : ι → ℂ) (k : ℕ) :
    expVal (H^k) ψ = ((∑ i, (hH.eigenvalues i)^k *
      weight (hH.eigenvectorUnitary.valᴴ *ᵥ ψ) i : ℝ) : ℂ) := by
  let U := hH.eigenvectorUnitary
  let d := fun i => (hH.eigenvalues i : ℂ)
  let B := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hspec : H = B (diagonal d) := hH.spectral_theorem
  have hp : H^k = U.val * diagonal (d^k) * U.valᴴ := by
    rw [hspec, ← map_pow, Matrix.diagonal_pow]
    rfl
  have hmove (y : ι → ℂ) : vdot ψ (U.val *ᵥ y) = vdot (U.valᴴ *ᵥ ψ) y := by
    change star ψ ⬝ᵥ U.val *ᵥ y = star (U.valᴴ *ᵥ ψ) ⬝ᵥ y
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  rw [hp, expVal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmove]
  rw [vdot, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.pow_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_left_comm, star_mul_self_eq_normSq]
  rfl

/-- A normalized input remains normalized in the Hamiltonian eigenbasis,
where its matrix variance equals the paper's weighted variance. -/
theorem matrixVariance_spectral (hH : H.IsHermitian) (hψ : IsState ψ) :
    let φ := hH.eigenvectorUnitary.valᴴ *ᵥ ψ
    IsState φ ∧ matrixVariance H ψ = energyVariance hH.eigenvalues φ := by
  intro φ
  have hm := hermitian_moment hH ψ 0
  rw [pow_zero, expVal, Matrix.one_mulVec, vdot_self, show normSq ψ = 1 from hψ] at hm
  simp only [pow_zero, one_mul] at hm
  have h₁ := hermitian_moment hH ψ 1
  have h₂ := hermitian_moment hH ψ 2
  simp only [pow_one] at h₁
  rw [pow_two H] at h₂
  refine ⟨Complex.ofReal_injective hm.symm, ?_⟩
  rw [matrixVariance, h₁, h₂, Complex.ofReal_re, Complex.ofReal_re]
  rfl

/-- The Hamiltonian and the rank-one projector transform in the same
basis. The commutator has the original sign convention of Lemma 9. -/
theorem hermitian_bracket_spectral (hH : H.IsHermitian) (ψ : ι → ℂ) :
    let U := hH.eigenvectorUnitary.val
    let φ := Uᴴ *ᵥ ψ
    commutator H (pureState ψ) =
      U * commutator (diagHam hH.eigenvalues) (pureState φ) * Uᴴ := by
  intro U φ
  let B := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hs : H = B (diagHam hH.eigenvalues) := hH.spectral_theorem
  have he : U *ᵥ φ = ψ := by rw [show φ = Uᴴ *ᵥ ψ from rfl, mulVec_mulVec, hu, one_mulVec]
  have hp : B (pureState φ) = pureState ψ := by
    change U * vecMulVec φ (star φ) * Uᴴ = vecMulVec ψ (star ψ)
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, he]
  change commutator H (pureState ψ) = B (commutator (diagHam hH.eigenvalues) (pureState φ))
  rw [commutator, commutator, map_sub, map_mul, map_mul, hp, ← hs]

private theorem hsNormSq_left (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hsNormSq (U.val * A) = hsNormSq A := by
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hnorm (x : ι → ℂ) : normSq (U.val *ᵥ x) = normSq x := by
    apply Complex.ofReal_injective
    rw [← vdot_self, ← vdot_self]
    change star (U.val *ᵥ x) ⬝ᵥ U.val *ᵥ x = star x ⬝ᵥ x
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]
  unfold hsNormSq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => Complex.normSq (A i j))]
  exact Finset.sum_congr rfl fun j _ => hnorm (fun i => A i j)

omit [DecidableEq ι] in
private theorem hsNormSq_adj (A : Matrix ι ι ℂ) : hsNormSq Aᴴ = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

/-- Lemma 9 in the original coordinates of an arbitrary Hermitian matrix. -/
theorem lemma9_hermitian (hH : H.IsHermitian) (hψ : IsState ψ) :
    hsNormSq (commutator H (pureState ψ)) = 2 * matrixVariance H ψ := by
  let U := hH.eigenvectorUnitary
  let K := commutator (diagHam hH.eigenvalues) (pureState (U.valᴴ *ᵥ ψ))
  obtain ⟨hφ, hv⟩ := matrixVariance_spectral hH hψ
  have hc : commutator H (pureState ψ) = U.val * K * U.valᴴ :=
    hermitian_bracket_spectral hH ψ
  rw [hc, ← hsNormSq_adj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hsNormSq_left, hsNormSq_adj, hsNormSq_left, hv]
  exact lemma9_bracketVarianceDuality _ _ hφ

/-- Nonnegativity of the variance in the original basis. -/
theorem matrixVariance_nonneg (hH : H.IsHermitian) (hψ : IsState ψ) :
    0 ≤ matrixVariance H ψ := by
  have h : 0 ≤ hsNormSq (commutator H (pureState ψ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [lemma9_hermitian hH hψ] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

omit [DecidableEq ι] in
private theorem compress_pure (A : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    pureState ψ * A * pureState ψ = expVal A ψ • pureState ψ := by
  change vecMulVec ψ (star ψ) * A * vecMulVec ψ (star ψ) = _
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  change ψ i * (expVal A ψ * star (ψ j)) = expVal A ψ * (ψ i * star (ψ j))
  ring

/-- The commutator of a Hermitian matrix with a pure state satisfies a
cubic identity, including the zero variance case. -/
theorem pure_bracket_cube (hH : H.IsHermitian) (hψ : IsState ψ) :
    let K := commutator H (pureState ψ)
    K^3 = ((-matrixVariance H ψ : ℝ) : ℂ) • K := by
  intro K
  let P := pureState ψ
  let E := expVal H ψ
  let M := expVal (H * H) ψ
  have hP : P * P = P := pureState_mul_self hψ
  have hE : P * H * P = E • P := compress_pure H ψ
  have hM : P * (H * H) * P = M • P := compress_pure (H * H) ψ
  have h₁ : K * P = H * P - E • P := by
    change (H * P - P * H) * P = _
    rw [sub_mul, Matrix.mul_assoc H P P, hP, hE]
  have h₂ : K * (H * P) = E • (H * P) - M • P := by
    change (H * P - P * H) * (H * P) = _
    rw [sub_mul, Matrix.mul_assoc H P, ← Matrix.mul_assoc P H P,
      ← Matrix.mul_assoc (P * H) H, Matrix.mul_assoc P H H, hE, hM, Matrix.mul_smul]
  have hk₁ : K * K * P = (E^2 - M) • P := by
    rw [Matrix.mul_assoc, h₁, mul_sub, h₂, Matrix.mul_smul, h₁]
    module
  have hk₂ : K * K * (H * P) = (E^2 - M) • (H * P) := by
    rw [Matrix.mul_assoc K K, h₂, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      h₁, h₂]
    module
  have hh : (H * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
  have hv : E^2 - M = ((-matrixVariance H ψ : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [E, M, matrixVariance, pow_two, expectation_im hH, expectation_im hh]
  calc
    K^3 = K * K * (H * P - P * H) := by rw [pow_succ, pow_two]; rfl
    _ = (E^2 - M) • (H * P - P * H) := by
      rw [mul_sub, ← Matrix.mul_assoc (K * K) P H, hk₁, hk₂, Matrix.smul_mul, smul_sub]
    _ = _ := by rw [hv]; rfl

end Qatlib.Papers.ImagDBrak24.MainResults
