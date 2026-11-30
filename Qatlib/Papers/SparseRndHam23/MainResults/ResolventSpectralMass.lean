/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SparseRndHam23.MainResults.SourceModel
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Resolvent bounds and low-energy spectral mass

The resolvent of a finite Hermitian Hamiltonian with positive imaginary shift
has a dimension-independent Euclidean operator norm bound. Its even absolute
trace moments can be computed from the eigenvalues of the Hamiltonian. A single
resolvent probe then gives a lower bound on the number of eigenvalues below an
energy threshold, counted with multiplicity.

These deterministic estimates concern [ChenDalzellBertaBrandaoTropp2023],
Theorems III.2 and IV.2, and the spectral counting step in Appendix C.2 of the
[preprint](https://arxiv.org/abs/2302.03394v1).
Random ensemble comparison, trace concentration, and phase-estimation circuit
costs require separate arguments.
-/

set_option autoImplicit false

noncomputable section

open Matrix Unitary
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace Qatlib.Papers.SparseRndHam23.MainResults

open Qatlib.Papers.SparseRndHam23.MainResults

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H K : Matrix ι ι ℂ} {ω η : ℝ}

/-- The diagonal entries of the shifted Hamiltonian in its Hermitian eigenbasis. -/
private def shiftedEigenvalue (hH : H.IsHermitian) (ω η : ℝ) (i : ι) : ℂ :=
  (hH.eigenvalues i : ℂ) - (ω : ℂ) + (η : ℂ) * Complex.I

/-- The squared modulus of a shifted eigenvalue is the squared distance from the pole. -/
private theorem norm_shiftedEigenvalue_sq (hH : H.IsHermitian) (ω η : ℝ) (i : ι) :
    ‖shiftedEigenvalue hH ω η i‖ ^ 2 = (hH.eigenvalues i - ω) ^ 2 + η ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [shiftedEigenvalue, Complex.mul_re, Complex.mul_im, pow_two]

/-- A positive imaginary shift lies outside the spectrum of every Hermitian matrix. -/
private theorem shiftedEigenvalue_ne_zero (hH : H.IsHermitian) (hη : 0 < η) (i : ι) :
    shiftedEigenvalue hH ω η i ≠ 0 := by
  intro he
  have hn := norm_shiftedEigenvalue_sq hH ω η i
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
  nlinarith

/-- Unitary diagonalization of the shifted matrix in the basis of the Hamiltonian. -/
private theorem zResolvent_diagonalization (hH : H.IsHermitian) (ω η : ℝ) :
    zResolvent H ω η =
      conjStarAlgAut ℂ _ hH.eigenvectorUnitary (diagonal (shiftedEigenvalue hH ω η)) := by
  rw [show diagonal (shiftedEigenvalue hH ω η) =
      diagonal (fun i => (hH.eigenvalues i : ℂ)) - (ω : ℂ) • 1 +
        ((η : ℂ) * Complex.I) • 1 by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [shiftedEigenvalue]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]]
  simp only [map_add, map_sub, map_smul, map_one]
  have hdiag : H = conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (diagonal fun i => (hH.eigenvalues i : ℂ)) := hH.spectral_theorem
  rw [← hdiag]
  rfl

/-- The shifted matrix times the conjugate of the diagonal inverse is the identity. -/
private theorem zResolvent_mul_diagonal_inv (hH : H.IsHermitian) (hη : 0 < η) :
    zResolvent H ω η *
      conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (diagonal fun i => (shiftedEigenvalue hH ω η i)⁻¹) = 1 := by
  rw [zResolvent_diagonalization hH, ← map_mul, diagonal_mul_diagonal]
  simp [shiftedEigenvalue_ne_zero hH hη]

/-- In the Hamiltonian eigenbasis the resolvent is diagonal with reciprocal entries. -/
private theorem resolvent_diagonalization (hH : H.IsHermitian) (hη : 0 < η) :
    resolvent H ω η =
      conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (diagonal fun i => (shiftedEigenvalue hH ω η i)⁻¹) :=
  Matrix.inv_eq_right_inv (zResolvent_mul_diagonal_inv hH hη)

/-- The Euclidean operator norm of a Hermitian resolvent is at most the reciprocal
imaginary shift, with constant one in every dimension. -/
theorem resolvent_opNorm_le (hH : H.IsHermitian) (hη : 0 < η) :
    ‖resolvent H ω η‖ ≤ η⁻¹ := by
  rw [resolvent_diagonalization hH hη, conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [norm_inv]
  apply inv_anti₀ hη
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_shiftedEigenvalue_sq]
  linarith [sq_nonneg (hH.eigenvalues i - ω)]

/-- The difference of two Hermitian resolvents at the same pole is bounded by
the Hamiltonian perturbation in Euclidean operator norm times the inverse square
of the imaginary shift. -/
theorem resolvent_sub_opNorm_le (hH : H.IsHermitian) (hK : K.IsHermitian) (hη : 0 < η) :
    ‖resolvent H ω η - resolvent K ω η‖ ≤ (η⁻¹)^2 * ‖H - K‖ := by
  have hright (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
      zResolvent A ω η * resolvent A ω η = 1 := by
    rw [resolvent_diagonalization hA hη]
    exact zResolvent_mul_diagonal_inv hA hη
  have hleft := mul_eq_one_comm.mp (hright H hH)
  have he : resolvent H ω η - resolvent K ω η =
      resolvent H ω η * (K - H) * resolvent K ω η := by
    rw [show K - H = zResolvent K ω η - zResolvent H ω η by unfold zResolvent; abel,
      mul_sub, sub_mul, mul_assoc (resolvent H ω η), hright K hK, hleft, mul_one, one_mul]
  rw [he]
  calc
    _ ≤ ‖resolvent H ω η * (K - H)‖ * ‖resolvent K ω η‖ := norm_mul_le _ _
    _ ≤ (η⁻¹ * ‖K - H‖) * η⁻¹ := by
      gcongr
      · exact (norm_mul_le (resolvent H ω η) (K - H)).trans
          (mul_le_mul_of_nonneg_right (resolvent_opNorm_le hH hη) (norm_nonneg _))
      · exact resolvent_opNorm_le hK hη
    _ = (η⁻¹)^2 * ‖H - K‖ := by rw [norm_sub_rev K H]; ring

/-- The trace of a matrix is invariant under conjugation by a unitary. -/
private theorem trace_conjStarAlgAut (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The absolute trace moment of even order is the real trace of the corresponding
power of the Gram matrix. -/
theorem traceAbsPow_even (k : ℕ) (A : Matrix ι ι ℂ) :
    traceAbsPow (2 * k) A = (((Aᴴ * A)^k).trace).re := by
  let hG := isHermitian_conjTranspose_mul_self A
  have hnonneg (i : ι) : 0 ≤ hG.eigenvalues i :=
    (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  change (∑ i, (max 0 (hG.eigenvalues i)) ^ (((2 * k : ℕ) : ℝ) / 2)) = _
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    max_eq_right (hnonneg _), Real.rpow_natCast]
  conv_rhs => rw [hG.spectral_theorem, ← map_pow, trace_conjStarAlgAut, diagonal_pow, trace_diagonal]
  simp [← Complex.ofReal_pow]

/-- The even absolute trace moment of a Hermitian resolvent is a sum of reciprocal
powers of squared distances from the pole, with one term per eigenvalue. -/
theorem traceAbsPow_resolvent_even (hH : H.IsHermitian) (hη : 0 < η) (k : ℕ) :
    traceAbsPow (2 * k) (resolvent H ω η) =
      ∑ i, (((hH.eigenvalues i - ω)^2 + η^2)⁻¹)^k := by
  rw [traceAbsPow_even, resolvent_diagonalization hH hη, ← star_eq_conjTranspose, ← map_star,
    ← map_mul, ← map_pow, trace_conjStarAlgAut, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, diagonal_pow, trace_diagonal]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((star ((shiftedEigenvalue hH ω η i)⁻¹) *
    (shiftedEigenvalue hH ω η i)⁻¹)^k).re = _
  rw [Complex.star_def, Complex.conj_mul', norm_inv, ← Complex.ofReal_pow,
    inv_pow ‖shiftedEigenvalue hH ω η i‖ 2, norm_shiftedEigenvalue_sq, ← Complex.ofReal_pow,
    Complex.ofReal_re]

open Classical in
/-- A resolvent probe centered at ω certifies a count of eigenvalues at most ω + δ.
The leakage term uses the dimension times the largest possible weight of an
eigenvalue above the threshold. The moment is the unnormalized trace. -/
theorem spectral_count_ge_resolvent_moment (hH : H.IsHermitian) (hη : 0 < η)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (η^2)^k * traceAbsPow (2 * k) (resolvent H ω η) -
      (Fintype.card ι : ℝ) * (η^2 / (δ^2 + η^2))^k ≤
        ((Finset.univ.filter fun i => hH.eigenvalues i ≤ ω + δ).card : ℝ) := by
  rw [traceAbsPow_resolvent_even hH hη, Finset.mul_sum, sub_le_iff_le_add]
  calc
    _ ≤ ∑ i : ι, ((if hH.eigenvalues i ≤ ω + δ then 1 else 0) : ℝ) +
        ∑ _i : ι, (η^2 / (δ^2 + η^2))^k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hpos : 0 < (hH.eigenvalues i - ω)^2 + η^2 := by positivity
      rw [← mul_pow, ← div_eq_mul_inv]
      split_ifs with hi
      · have hb : η^2 / ((hH.eigenvalues i - ω)^2 + η^2) ≤ 1 :=
          (div_le_one hpos).2 (by nlinarith [sq_nonneg (hH.eigenvalues i - ω)])
        have hp := pow_le_pow_left₀ (by positivity) hb k
        simp only [one_pow] at hp
        linarith [show 0 ≤ (η^2 / (δ^2 + η^2))^k by positivity]
      · rw [zero_add]
        apply pow_le_pow_left₀ (by positivity)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hd : δ ≤ hH.eigenvalues i - ω := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ hH.eigenvalues i - ω + δ by linarith)]
    _ = _ := by simp [Finset.sum_boole]

end Qatlib.Papers.SparseRndHam23.MainResults
