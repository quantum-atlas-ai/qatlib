/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Spectral elimination of a Hermitian block

The Moore–Penrose inverse of a finite real symmetric or complex Hermitian matrix
inverts its nonzero eigenvalues and leaves its kernel at zero. The corresponding
support projection detects its actual range. These operations define elimination
with a singular pivot using the same block order as ordinary Schur elimination.
-/

namespace Qatlib.Foundations.MatrixAlgebra.SchurComplement

open Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  {D : Matrix n n 𝕜}

/-- The spectral Moore–Penrose inverse, with zero eigenvalues mapped to zero.
Its inverse identities apply to Hermitian matrices. -/
noncomputable def spectralPinv (D : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  cfc (fun t : ℝ => t⁻¹) D

/-- The spectral projection onto the nonzero eigenvalues of a Hermitian matrix. -/
noncomputable def spectralSupport (D : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  cfc (fun t : ℝ => if t = 0 then 0 else 1) D

/-- Every real function is continuous on the finite real spectrum of a Hermitian matrix. -/
private theorem continuousOn_spectrum (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ D) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- The Moore–Penrose inverse uses the reciprocal on each eigenvalue in an orthonormal
eigenbasis. In particular, the formula applies when some eigenvalues vanish. -/
theorem spectralPinv_eq_spectral (hD : D.IsHermitian) :
    spectralPinv D = hD.cfc (fun t => t⁻¹) :=
  hD.cfc_eq _

/-- The spectral Moore–Penrose inverse is Hermitian. -/
theorem isHermitian_spectralPinv (D : Matrix n n 𝕜) : (spectralPinv D).IsHermitian := by
  show star (spectralPinv D) = spectralPinv D
  simpa only [spectralPinv, star_trivial] using
    (cfc_star (fun t : ℝ => t⁻¹) D).symm

/-- Left multiplication of the pseudoinverse by its Hermitian pivot produces the
projection onto the nonzero spectral support. -/
theorem mul_spectralPinv (hD : D.IsHermitian) :
    D * spectralPinv D = spectralSupport D := by
  have h := cfc_mul (fun t : ℝ => t) (fun t => t⁻¹) D
    (continuousOn_spectrum _) (continuousOn_spectrum _)
  rw [cfc_id' ℝ D hD.isSelfAdjoint] at h
  rw [spectralPinv, ← h, spectralSupport]
  apply cfc_congr
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

/-- The product with the pseudoinverse in the opposite order gives the same projection. -/
theorem spectralPinv_mul (hD : D.IsHermitian) :
    spectralPinv D * D = spectralSupport D := by
  have h := cfc_mul (fun t : ℝ => t⁻¹) (fun t => t) D
    (continuousOn_spectrum _) (continuousOn_spectrum _)
  rw [cfc_id' ℝ D hD.isSelfAdjoint] at h
  rw [spectralPinv, ← h, spectralSupport]
  apply cfc_congr
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

/-- The support projection fixes the pivot on its left. -/
theorem spectralSupport_mul_self (hD : D.IsHermitian) : spectralSupport D * D = D := by
  have h := cfc_mul (fun t : ℝ => if t = 0 then 0 else 1) (fun t => t) D
    (continuousOn_spectrum _) (continuousOn_spectrum _)
  rw [cfc_id' ℝ D hD.isSelfAdjoint] at h
  calc
    spectralSupport D * D = cfc (fun t : ℝ => (if t = 0 then 0 else 1) * t) D := h.symm
    _ = cfc (fun t : ℝ => t) D := by
      apply cfc_congr
      intro t _
      by_cases ht : t = 0 <;> simp [ht]
    _ = D := cfc_id' ℝ D hD.isSelfAdjoint

/-- The support projection fixes the pseudoinverse on its right. -/
theorem spectralPinv_mul_support (D : Matrix n n 𝕜) :
    spectralPinv D * spectralSupport D = spectralPinv D := by
  rw [spectralPinv, spectralSupport, ← cfc_mul _ _ _
    (continuousOn_spectrum _) (continuousOn_spectrum _)]
  apply cfc_congr
  intro t _
  by_cases ht : t = 0 <;> simp [ht]

/-- The spectral inverse satisfies the four Moore–Penrose equations for a Hermitian pivot. -/
theorem spectralPinv_penrose (hD : D.IsHermitian) :
    D * spectralPinv D * D = D ∧ spectralPinv D * D * spectralPinv D = spectralPinv D ∧
      (D * spectralPinv D).IsHermitian ∧ (spectralPinv D * D).IsHermitian := by
  have hP : (D * spectralPinv D).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hD.eq, (isHermitian_spectralPinv D).eq,
      spectralPinv_mul hD, ← mul_spectralPinv hD]
  refine ⟨by rw [mul_spectralPinv hD, spectralSupport_mul_self hD], ?_, hP, ?_⟩
  · rw [Matrix.mul_assoc, mul_spectralPinv hD, spectralPinv_mul_support]
  · rwa [spectralPinv_mul hD, ← mul_spectralPinv hD]

/-- The support projection is idempotent, including for singular and zero pivots. -/
theorem spectralSupport_idempotent (hD : D.IsHermitian) :
    spectralSupport D * spectralSupport D = spectralSupport D := by
  rw [← mul_spectralPinv hD, ← Matrix.mul_assoc, (spectralPinv_penrose hD).1]

/-- A vector belongs to the pivot's actual linear image exactly when the support fixes it. -/
theorem mem_range_iff_spectralSupport (hD : D.IsHermitian) (v : n → 𝕜) :
    v ∈ LinearMap.range D.mulVecLin ↔ spectralSupport D *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    change spectralSupport D *ᵥ (D *ᵥ w) = D *ᵥ w
    rw [mulVec_mulVec, spectralSupport_mul_self hD]
  · intro h
    refine ⟨spectralPinv D *ᵥ v, ?_⟩
    change D *ᵥ (spectralPinv D *ᵥ v) = v
    rwa [mulVec_mulVec, mul_spectralPinv hD]

/-- For a nonsingular Hermitian pivot the spectral inverse agrees with the matrix inverse. -/
theorem spectralPinv_eq_inv (hD : D.IsHermitian) (hdet : IsUnit D.det) :
    spectralPinv D = D⁻¹ := by
  have h := congrArg (fun X : Matrix n n 𝕜 => D⁻¹ * X * D⁻¹)
    (spectralPinv_penrose hD).1
  change D⁻¹ * (D * spectralPinv D * D) * D⁻¹ = D⁻¹ * D * D⁻¹ at h
  rw [← Matrix.mul_assoc D⁻¹ (D * spectralPinv D) D,
    Matrix.nonsing_inv_mul_cancel_left D _ hdet, Matrix.mul_nonsing_inv_cancel_right D _ hdet,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at h
  exact h

/-- The generalized Schur complement of the bottom-right block in `[A B; C D]`. -/
noncomputable def generalizedSchur (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (C : Matrix n m 𝕜) (D : Matrix n n 𝕜) : Matrix m m 𝕜 :=
  A - B * spectralPinv D * C

end Qatlib.Foundations.MatrixAlgebra.SchurComplement
