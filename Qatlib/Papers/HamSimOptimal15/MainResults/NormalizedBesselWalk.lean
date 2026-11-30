/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamSimOptimal15.MainResults.BesselTruncation
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Normalized Bessel truncation of a supplied walk

[BerryChildsKothari2015], Eqs. (38)–(42) and (85)–(87), normalize the finite Laurent
polynomial by the value of the same polynomial at the trivial phase. The Jacobi–Anger tail
controls both the spectral response and this denominator. We prove an explicit operator-norm
bound in a supplied unitary spectral basis. The bound is uniform in the phase and retains the
denominator factor. Construction of the walk from sparse access is outside this model.
-/

set_option autoImplicit false

open Qatlib.Concepts.QsvtCore.PhaseExistence
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace Qatlib.Papers.HamSimOptimal15.MainResults

/-- The scalar cutoff through orders `-k` to `k` with the zero mode counted once. -/
noncomputable def walkBesselBand (k : ℕ) (t θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (k + 1), (lcJAp t θ m + (if m = 0 then 0 else lcJAn t θ m))

/-- The exact response of the signed infinite Bessel series. -/
noncomputable def exactWalkMode (t θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (-(t : ℂ) * ((Real.sin θ : ℝ) : ℂ)))

/-- The explicit two-sided tail majorant used for the cutoff and its normalizer. -/
noncomputable def walkBesselTail (k : ℕ) (t : ℝ) : ℝ :=
  4 * (t / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)

/-- The normalization-corrected scalar response of Eq. (42). -/
noncomputable def normalizedWalkMode (k : ℕ) (t θ : ℝ) : ℂ :=
  walkBesselBand k t θ / walkBesselBand k t 0

/-- The exact response is a unit-modulus phase. -/
theorem norm_exact_walk_mode (t θ : ℝ) : ‖exactWalkMode t θ‖ = 1 := by
  rw [exactWalkMode, Complex.norm_exp]
  simp

/-- The two-sided scalar approximation including both signs of the walk angle. -/
theorem walk_bessel_band_error (k : ℕ) (t θ : ℝ) (ht : 0 ≤ t) (hk : t ≤ (k : ℝ)) :
    ‖walkBesselBand k t θ - exactWalkMode t θ‖ ≤ walkBesselTail k t := by
  rw [norm_sub_rev, exactWalkMode, walkBesselBand, walkBesselTail, div_pow, ← mul_div_assoc,
    div_div]
  exact lcBesselJacobiAnger_tail (k + 1) t θ ht (by simpa using hk)

/-- The normalizing sum is bounded away from zero whenever the tail majorant is below one. -/
theorem walk_bessel_normalizer_lower (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hk : t ≤ (k : ℝ)) :
    1 - walkBesselTail k t ≤ ‖walkBesselBand k t 0‖ := by
  have h := walk_bessel_band_error k t 0 ht hk
  have hz : exactWalkMode t 0 = 1 := by simp [exactWalkMode]
  rw [hz] at h
  have hnorm : (1 : ℝ) ≤ ‖walkBesselBand k t 0‖ + ‖walkBesselBand k t 0 - 1‖ := by
    simpa only [show walkBesselBand k t 0 - (walkBesselBand k t 0 - 1) = 1 by ring, norm_one]
      using norm_sub_le (walkBesselBand k t 0) (walkBesselBand k t 0 - 1)
  linarith

/-- Dividing by the truncated coefficient sum gives a uniform normalized phase error. -/
theorem normalized_walk_mode_error (k : ℕ) (t θ : ℝ) (ht : 0 ≤ t) (hk : t ≤ (k : ℝ))
    (hsmall : walkBesselTail k t < 1) :
    ‖normalizedWalkMode k t θ - exactWalkMode t θ‖ ≤
      2 * walkBesselTail k t / (1 - walkBesselTail k t) := by
  let d := walkBesselBand k t 0
  let p := walkBesselBand k t θ
  let u := exactWalkMode t θ
  let ε := walkBesselTail k t
  have hlo : 0 < 1 - ε := sub_pos.mpr hsmall
  have hd : 1 - ε ≤ ‖d‖ := walk_bessel_normalizer_lower k t ht hk
  have hdpos := hlo.trans_le hd
  have hd0 : d ≠ 0 := norm_pos_iff.mp hdpos
  have hp : ‖p - u‖ ≤ ε := walk_bessel_band_error k t θ ht hk
  have hε : 0 ≤ ε := (norm_nonneg _).trans hp
  have hδ : ‖1 - d‖ ≤ ε := by
    rw [norm_sub_rev]
    simpa [d, exactWalkMode] using walk_bessel_band_error k t 0 ht hk
  have hu : ‖u‖ = 1 := norm_exact_walk_mode t θ
  change ‖p / d - u‖ ≤ 2 * ε / (1 - ε)
  rw [show p / d - u = ((p - u) + u * (1 - d)) / d by field_simp; ring, norm_div]
  have htop : ‖(p - u) + u * (1 - d)‖ ≤ 2 * ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hu, one_mul]
    linarith
  exact (div_le_div_of_nonneg_right htop hdpos.le).trans
    (div_le_div_of_nonneg_left (by positivity) hlo hd)

/-- The actual Laurent cutoff applied to a walk and its adjoint, before normalization. -/
noncomputable def walkBesselMatrix {I : Type} [Fintype I] [DecidableEq I] (k : ℕ)
    (t : ℝ) (U : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ m ∈ Finset.range (k + 1), (((lcBesselJ m t : ℝ) : ℂ) • U ^ m +
    (if m = 0 then 0 else ((-1 : ℂ) ^ m * ((lcBesselJ m t : ℝ) : ℂ)) • U.conjTranspose ^ m))

/-- The Laurent cutoff with the coefficient normalization in Eq. (42). -/
noncomputable def normalizedWalkMatrix {I : Type} [Fintype I] [DecidableEq I] (k : ℕ)
    (t : ℝ) (U : Matrix I I ℂ) : Matrix I I ℂ :=
  (walkBesselBand k t 0)⁻¹ • walkBesselMatrix k t U

/-- Raising a walk eigenphase to a natural power gives the corresponding Fourier mode. -/
private theorem walk_phase_pow (θ : ℝ) (m : ℕ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) ^ m =
      Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- The adjoint phase gives the opposite Fourier mode. -/
private theorem walk_adjoint_phase_pow (θ : ℝ) (m : ℕ) :
    star (Complex.exp (-(Complex.I * (θ : ℂ)))) ^ m =
      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) := by
  change (starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ))))) ^ m = _
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Evaluating the Laurent word on a diagonal walk gives one scalar cutoff per eigenphase. -/
theorem walk_bessel_matrix_diagonal {I : Type} [Fintype I] [DecidableEq I] (k : ℕ)
    (t : ℝ) (θ : I → ℝ) :
    walkBesselMatrix k t (Matrix.diagonal (fun i => Complex.exp (-(Complex.I * (θ i : ℂ))))) =
      Matrix.diagonal (fun i => walkBesselBand k t (θ i)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [walkBesselMatrix, walkBesselBand, Matrix.sum_apply, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
    by_cases hm : m = 0
    · simp [hm, lcJAp]
    · have hstar : star (fun j => Complex.exp (-(Complex.I * (θ j : ℂ)))) i ^ m =
          Complex.exp (Complex.I * ((m : ℂ) * (θ i : ℂ))) := walk_adjoint_phase_pow (θ i) m
      simp only [ite_eq_right hm, Matrix.smul_apply, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_pow, Matrix.diagonal_apply_eq, smul_eq_mul, Pi.pow_apply,
        lcJAp, lcJAn, walk_phase_pow, hstar]
  · simp only [walkBesselMatrix, Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m = 0
    · simp [hij, hm]
    · simp [hij, hm, Matrix.diagonal_pow, Matrix.diagonal_conjTranspose]

/-- The Laurent polynomial commutes with a unitary change of basis. -/
theorem walk_bessel_matrix_conj {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (t : ℝ)
    (V : unitary (Matrix I I ℂ)) (U : Matrix I I ℂ) :
    walkBesselMatrix k t (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) V U) =
      Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) V (walkBesselMatrix k t U) := by
  simp only [walkBesselMatrix, map_sum, map_add, map_smul, map_pow, ← Matrix.star_eq_conjTranspose,
    apply_ite, map_zero, map_star]

/-- The normalized Laurent walk approximates the exact spectral evolution in operator norm
when a unitary spectral basis with the stated phases is supplied. -/
theorem normalized_walk_operator_error {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (t : ℝ)
    (θ : I → ℝ) (V : unitary (Matrix I I ℂ)) (ht : 0 ≤ t) (hk : t ≤ (k : ℝ))
    (hsmall : walkBesselTail k t < 1) :
    let C := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) V
    ‖normalizedWalkMatrix k t
        (C (Matrix.diagonal (fun i => Complex.exp (-(Complex.I * (θ i : ℂ)))))) -
      C (Matrix.diagonal (fun i => exactWalkMode t (θ i)))‖ ≤
      2 * walkBesselTail k t / (1 - walkBesselTail k t) := by
  dsimp only
  rw [normalizedWalkMatrix, walk_bessel_matrix_conj, walk_bessel_matrix_diagonal,
    ← map_smul, ← map_sub, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  rw [(StarAlgEquiv.isometry (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) V)).norm_map_of_map_zero
      (map_zero _), Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by
    apply div_nonneg
    · unfold walkBesselTail
      positivity
    · exact (sub_pos.mpr hsmall).le)).mpr fun i => ?_
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, normalizedWalkMode, div_eq_mul_inv,
    mul_comm] using normalized_walk_mode_error k t (θ i) ht hk hsmall

end Qatlib.Papers.HamSimOptimal15.MainResults
