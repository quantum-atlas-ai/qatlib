/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.SchurComplement.SpectralElimination

@[expose] public section

/-!
# Schur complements and boundary energy

For a positive semidefinite block matrix, the eliminated corner supports the
whole lower-left block. Completing the square gives the boundary energy as an
attained minimum, with the ambiguity in its extensions given by the kernel of
the corner. For a row-block Gram matrix, elimination restricts the retained
rows to the kernel of the discarded rows, as required for restricted boundary
Laplacians.
-/

namespace Qatlib.Foundations.MatrixAlgebra.SchurComplement

open Matrix
open scoped MatrixOrder ComplexOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
  {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}

/-- In a positive semidefinite block matrix, a null vector of the eliminated corner
also vanishes under the upper-right block. -/
theorem mulVec_eq_zero_of_pivot_mulVec_eq_zero
    (h : (fromBlocks A B Bᴴ D).PosSemidef) {z : n → 𝕜} (hz : D *ᵥ z = 0) :
    B *ᵥ z = 0 := by
  classical
  have hblock : fromBlocks A B Bᴴ D *ᵥ Sum.elim 0 z = Sum.elim (B *ᵥ z) 0 := by
    rw [fromBlocks_mulVec]
    change Sum.elim (A *ᵥ (0 : m → 𝕜) + B *ᵥ z) (Bᴴ *ᵥ (0 : m → 𝕜) + D *ᵥ z) = _
    simp [hz]
  have hzero := h.dotProduct_mulVec_zero_iff (x := Sum.elim 0 z)
  have hv : fromBlocks A B Bᴴ D *ᵥ Sum.elim 0 z = 0 := hzero.mp (by
    rw [hblock]
    have hstar : star (Sum.elim (0 : m → 𝕜) z) = Sum.elim (0 : m → 𝕜) (star z) := by
      ext (i | j) <;> simp
    rw [hstar, sumElim_dotProduct_sumElim, zero_dotProduct, dotProduct_zero, add_zero])
  rw [hblock] at hv
  exact funext fun i => congrFun hv (Sum.inl i)

variable [DecidableEq n]

/-- The lower-left block lies in the nonzero spectral support of a positive semidefinite pivot. -/
theorem spectralSupport_mul_adjoint (h : (fromBlocks A B Bᴴ D).PosSemidef) :
    spectralSupport D * Bᴴ = Bᴴ := by
  have hD : D.IsHermitian := (h.submatrix Sum.inr).isHermitian
  have hfix : B * spectralSupport D = B := by
    apply Matrix.mulVec_injective
    funext z
    have hz : D *ᵥ (z - spectralSupport D *ᵥ z) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← spectralPinv_mul hD, ← Matrix.mul_assoc,
        (spectralPinv_penrose hD).1, sub_self]
    have hb := mulVec_eq_zero_of_pivot_mulVec_eq_zero h hz
    rw [mulVec_sub, mulVec_mulVec, sub_eq_zero] at hb
    exact hb.symm
  have hs : (spectralSupport D).IsHermitian := by
    rw [← mul_spectralPinv hD]
    exact (spectralPinv_penrose hD).2.2.1
  simpa only [conjTranspose_mul, hs.eq] using congrArg Matrix.conjTranspose hfix

/-- The image of the lower-left block is contained in the image of the eliminated corner. -/
theorem range_adjoint_le_range_pivot (h : (fromBlocks A B Bᴴ D).PosSemidef) :
    LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin := by
  have hD : D.IsHermitian := (h.submatrix Sum.inr).isHermitian
  rintro _ ⟨x, rfl⟩
  apply (mem_range_iff_spectralSupport hD _).mpr
  rw [mulVecLin_apply, mulVec_mulVec, spectralSupport_mul_adjoint h]

/-- Block elimination by a lower unitriangular change of coordinates. The support
condition is sufficient for the factorization even without positivity. -/
theorem fromBlocks_eq_schur_congruence [DecidableEq m] (hD : D.IsHermitian)
    (hB : spectralSupport D * Bᴴ = Bᴴ) :
    fromBlocks A B Bᴴ D =
      (fromBlocks (1 : Matrix m m 𝕜) 0 (spectralPinv D * Bᴴ) 1)ᴴ *
        fromBlocks (generalizedSchur A B Bᴴ D) 0 0 D *
        fromBlocks (1 : Matrix m m 𝕜) 0 (spectralPinv D * Bᴴ) 1 := by
  let T := spectralPinv D * Bᴴ
  have hDT : D * T = Bᴴ := by
    simpa only [T, ← Matrix.mul_assoc, mul_spectralPinv hD] using hB
  have hTD : Tᴴ * D = B := by
    simpa only [conjTranspose_mul, hD.eq, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hDT
  change fromBlocks A B Bᴴ D =
    (fromBlocks (1 : Matrix m m 𝕜) 0 T 1)ᴴ *
      fromBlocks (generalizedSchur A B Bᴴ D) 0 0 D * fromBlocks 1 0 T 1
  have hS : generalizedSchur A B Bᴴ D = A - B * T := by
    simp only [generalizedSchur, T, Matrix.mul_assoc]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hTD, hDT, hS]

/-- The block energy is the Schur energy plus the pivot energy of the displacement
from the extension `-D⁺Bᴴx`. -/
theorem block_energy_eq_schur_add_pivot [DecidableEq m] (hD : D.IsHermitian)
    (hB : spectralSupport D * Bᴴ = Bᴴ) (x : m → 𝕜) (y : n → 𝕜) :
    star (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x y) =
      star x ⬝ᵥ (generalizedSchur A B Bᴴ D *ᵥ x) +
        star (y + (spectralPinv D * Bᴴ) *ᵥ x) ⬝ᵥ
          (D *ᵥ (y + (spectralPinv D * Bᴴ) *ᵥ x)) := by
  let T := spectralPinv D * Bᴴ
  have hf := fromBlocks_eq_schur_congruence (A := A) hD hB
  change fromBlocks A B Bᴴ D =
    (fromBlocks (1 : Matrix m m 𝕜) 0 T 1)ᴴ *
      fromBlocks (generalizedSchur A B Bᴴ D) 0 0 D * fromBlocks 1 0 T 1 at hf
  change _ = star x ⬝ᵥ _ + star (y + T *ᵥ x) ⬝ᵥ (D *ᵥ (y + T *ᵥ x))
  rw [hf]
  simp only [Matrix.mul_assoc, ← mulVec_mulVec]
  rw [dotProduct_mulVec, ← star_mulVec]
  simp only [fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    one_mulVec, zero_mulVec, add_zero, zero_add]
  rw [add_comm (T *ᵥ x) y]
  have hstar (u : m → 𝕜) (v : n → 𝕜) : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
    ext (i | j) <;> rfl
  rw [hstar, sumElim_dotProduct_sumElim]

/-- The Schur energy is attained at the canonical extension and is a lower bound
for the energy of every extension of the same boundary data. -/
theorem schur_energy_is_minimum [DecidableEq m] (h : (fromBlocks A B Bᴴ D).PosSemidef)
    (x : m → 𝕜) :
    IsLeast (Set.range fun y : n → 𝕜 =>
      RCLike.re (star (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x y)))
      (RCLike.re (star x ⬝ᵥ (generalizedSchur A B Bᴴ D *ᵥ x))) := by
  have hD : D.PosSemidef := h.submatrix Sum.inr
  have hB := spectralSupport_mul_adjoint h
  refine ⟨⟨-((spectralPinv D * Bᴴ) *ᵥ x), ?_⟩, ?_⟩
  · simp [block_energy_eq_schur_add_pivot hD.isHermitian hB]
  · rintro _ ⟨y, rfl⟩
    change _ ≤ RCLike.re (star (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x y))
    rw [block_energy_eq_schur_add_pivot hD.isHermitian hB, map_add, le_add_iff_nonneg_right]
    exact (RCLike.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg _)).1

/-- The generalized Schur complement of a positive semidefinite block matrix is
positive semidefinite, including when the eliminated corner is singular. -/
theorem posSemidef_generalizedSchur [DecidableEq m]
    (h : (fromBlocks A B Bᴴ D).PosSemidef) : (generalizedSchur A B Bᴴ D).PosSemidef := by
  have hA : A.PosSemidef := h.submatrix Sum.inl
  have hD : D.PosSemidef := h.submatrix Sum.inr
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.sub
    (isHermitian_mul_mul_conjTranspose B (isHermitian_spectralPinv D)), fun x => ?_⟩
  have hx := h.dotProduct_mulVec_nonneg (Sum.elim x (-((spectralPinv D * Bᴴ) *ᵥ x)))
  simpa [block_energy_eq_schur_add_pivot hD.isHermitian (spectralSupport_mul_adjoint h)] using hx

/-- Among the extensions of fixed boundary data, equality with the minimum holds
exactly when the displacement from the canonical extension is in the pivot kernel. -/
theorem block_energy_eq_schur_iff [DecidableEq m] (h : (fromBlocks A B Bᴴ D).PosSemidef)
    (x : m → 𝕜) (y : n → 𝕜) :
    star (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ Sum.elim x y) =
      star x ⬝ᵥ (generalizedSchur A B Bᴴ D *ᵥ x) ↔
        D *ᵥ (y + (spectralPinv D * Bᴴ) *ᵥ x) = 0 := by
  have hD : D.PosSemidef := h.submatrix Sum.inr
  rw [block_energy_eq_schur_add_pivot hD.isHermitian (spectralSupport_mul_adjoint h),
    ← hD.dotProduct_mulVec_zero_iff]
  constructor
  · intro he
    exact add_left_cancel (he.trans (add_zero _).symm)
  · intro he
    rw [he, add_zero]

end Qatlib.Foundations.MatrixAlgebra.SchurComplement
