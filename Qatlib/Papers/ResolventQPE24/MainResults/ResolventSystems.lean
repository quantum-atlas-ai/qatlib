/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ResolventQPE24.MainResults.Prelude
import Mathlib.Tactic.LinearCombination

/-!
# Inverse bounds and exact solutions for discretized resolvents

The circular and horizontal contours of [AlaseKaruvade2024], Lemmas 3.5 and 4.4,
give block-diagonal systems whose inverse norms are bounded by restricted Kreiss
constants in the Euclidean operator norm. Finiteness on the resolvent set is
expressed through invertibility along the contour and boundedness of the norm
range, since the matrix inverse and the real supremum are total in Lean.

On a finite superposition of right eigenvectors, the exact linear solve
multiplies each component by the reciprocal of its spectral offset at each
sample. This is the algebra used in Lemmas 3.6 and 4.5. Approximate quantum
state preparation and its query cost are outside this module's scope.

See the [arXiv preprint, version 1](https://arxiv.org/abs/2410.04837v1).
-/

public section

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.ResolventQPE24.MainResults.Prelude hiding resolvent

local notation "resolvent" => Qatlib.Papers.ResolventQPE24.MainResults.Prelude.resolvent

namespace Qatlib.Papers.ResolventQPE24.MainResults.ResolventSystems

/-- The action of a block-diagonal operator on a vector, restricted to one block. -/
private theorem blockDiagonal_mulVec_apply {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] (B : ι → Matrix m m ℂ) (v : (Σ _ : ι, m) → ℂ) (j : ι) (i : m) :
    (Matrix.blockDiagonal' B *ᵥ v) ⟨j, i⟩ = (B j *ᵥ fun k => v ⟨j, k⟩) i := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [Matrix.mulVec, dotProduct]
  · intro k _ hkj
    simp [Matrix.blockDiagonal'_apply_ne B i _ hkj.symm]
  · simp

/-- A bound common to every block bounds the spectral norm of their direct sum. -/
private theorem blockDiagonal_norm_le {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] (B : ι → Matrix m m ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ j, ‖B j‖ ≤ C) : ‖Matrix.blockDiagonal' B‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  change ‖(EuclideanSpace.equiv (Σ _ : ι, m) ℂ).symm
    (Matrix.blockDiagonal' B *ᵥ x)‖ ≤ C * ‖x‖
  have h j :
      ‖(EuclideanSpace.equiv m ℂ).symm (B j *ᵥ fun k => x ⟨j, k⟩)‖ ≤
        C * ‖(EuclideanSpace.equiv m ℂ).symm (fun k => x ⟨j, k⟩)‖ :=
    ((B j).l2_opNorm_mulVec ((EuclideanSpace.equiv m ℂ).symm (fun k => x ⟨j, k⟩))).trans
      (mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (∑ k : m, ‖(Matrix.blockDiagonal' B *ᵥ x) ⟨j, k⟩‖ ^ 2) ≤
    C ^ 2 * ∑ k : m, ‖x ⟨j, k⟩‖ ^ 2
  simp only [blockDiagonal_mulVec_apply]
  simpa only [EuclideanSpace.norm_sq_eq, mul_pow, PiLp.coe_symm_continuousLinearEquiv,
    WithLp.ofLp_toLp] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (h j)

/-- If every sampled shift is invertible, the system is invertible and its inverse is the direct
sum of the sampled resolvents. -/
theorem systemMatrix_inverse_blocks {n a : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin (2 ^ a) → ℂ) (hz : ∀ j, IsUnit ((z j • 1 - A).det)) :
    IsUnit (systemMatrix A z).det ∧
      (systemMatrix A z)⁻¹ = Matrix.blockDiagonal' (fun j => resolvent A (z j)) := by
  have hleft : Matrix.blockDiagonal' (fun j => resolvent A (z j)) * systemMatrix A z = 1 := by
    rw [systemMatrix, ← Matrix.blockDiagonal'_mul]
    have h : (fun j => resolvent A (z j) * (z j • 1 - A)) = 1 := by
      funext j
      exact Matrix.nonsing_inv_mul _ (hz j)
    rw [h, Matrix.blockDiagonal'_one]
  exact ⟨Matrix.isUnit_det_of_left_inverse hleft, Matrix.inv_eq_left_inv hleft⟩

/-- On a circle contained in the resolvent set with bounded resolvent norm, the restricted
Kreiss constant divided by the positive offset bounds the inverse norm at every grid size.
This gives the spectral estimate of [AlaseKaruvade2024], Lemma 3.5. -/
theorem unimodularSystem_inverse_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ θ : ℝ,
      IsUnit ((((1 + δ : ℂ) * Complex.exp (Complex.I * θ)) • 1 - A).det))
    (hbdd : BddAbove (Set.range fun θ : ℝ =>
      ‖resolvent A ((1 + δ : ℂ) * Complex.exp (Complex.I * θ))‖)) :
    ∀ a : ℕ, IsUnit (unimodularSystem (a := a) A δ).det ∧
      ‖(unimodularSystem (a := a) A δ)⁻¹‖ ≤ kreissCircle A δ / δ := by
  intro a
  let θ : Fin (2 ^ a) → ℝ := fun j => 2 * Real.pi * ((j : ℝ) / (2 : ℝ) ^ a)
  let z : Fin (2 ^ a) → ℂ := fun j => (1 + δ : ℂ) * Complex.exp (Complex.I * θ j)
  have hsys : unimodularSystem (a := a) A δ = systemMatrix A z := by
    unfold unimodularSystem
    congr 1
    funext j
    dsimp [z, θ]
    push_cast
    ring_nf
  obtain ⟨hu, hinv⟩ := systemMatrix_inverse_blocks A z (fun j => hreg (θ j))
  have hsup : ∀ t : ℝ, ‖resolvent A ((1 + δ : ℂ) * Complex.exp (Complex.I * t))‖ ≤
      sSup (Set.range fun t : ℝ =>
        ‖resolvent A ((1 + δ : ℂ) * Complex.exp (Complex.I * t))‖) :=
    fun t => le_csSup hbdd ⟨t, rfl⟩
  rw [hsys, hinv, kreissCircle, mul_div_cancel_left₀ _ hδ.ne']
  exact ⟨hu, blockDiagonal_norm_le _ ((norm_nonneg _).trans (hsup 0)) (fun j => hsup (θ j))⟩

/-- Rotating a horizontal shift by minus the imaginary unit preserves invertibility and the
spectral norm of the resolvent. -/
private theorem horizontal_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ x : ℝ)
    (h : IsUnit ((((δ : ℂ) + Complex.I * (-x : ℝ)) • 1 - (-Complex.I) • A).det)) :
    IsUnit ((((x : ℂ) + Complex.I * δ) • 1 - A).det) ∧
      ‖resolvent A ((x : ℂ) + Complex.I * δ)‖ =
        ‖resolvent ((-Complex.I) • A) ((δ : ℂ) + Complex.I * (-x : ℝ))‖ := by
  let R := resolvent ((-Complex.I) • A) ((δ : ℂ) + Complex.I * (-x : ℝ))
  have hrot : (-Complex.I) • (((x : ℂ) + Complex.I * δ) • 1 - A) =
      ((δ : ℂ) + Complex.I * (-x : ℝ)) • 1 - (-Complex.I) • A := by
    rw [smul_sub, smul_smul]
    congr 2
    push_cast
    linear_combination -(δ : ℂ) * Complex.I_sq
  have hleft : ((-Complex.I) • R) * (((x : ℂ) + Complex.I * δ) • 1 - A) = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, hrot]
    exact Matrix.nonsing_inv_mul _ h
  refine ⟨Matrix.isUnit_det_of_left_inverse hleft, ?_⟩
  rw [Qatlib.Papers.ResolventQPE24.MainResults.Prelude.resolvent, Matrix.inv_eq_left_inv hleft,
    norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- On a horizontal line contained in the resolvent set with bounded resolvent norm,
the rotated restricted Kreiss constant divided by the positive offset bounds the inverse
norm for every sampling radius and grid size. This proves the spectral estimate of
[AlaseKaruvade2024], Lemma 4.4. -/
theorem realSystem_inverse_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ y : ℝ, IsUnit ((((δ : ℂ) + Complex.I * y) • 1 - (-Complex.I) • A).det))
    (hbdd : BddAbove (Set.range fun y : ℝ =>
      ‖resolvent ((-Complex.I) • A) ((δ : ℂ) + Complex.I * y)‖)) :
    ∀ (ρ : ℝ) (a : ℕ), IsUnit (realSystem (a := a) A δ ρ).det ∧
      ‖(realSystem (a := a) A δ ρ)⁻¹‖ ≤ kreissStrip ((-Complex.I) • A) δ / δ := by
  intro ρ a
  let x : Fin (2 ^ a) → ℝ := fun j => gammaReal ρ ((j : ℝ) / (2 : ℝ) ^ a)
  let z : Fin (2 ^ a) → ℂ := fun j => (x j : ℂ) + Complex.I * δ
  have h j := horizontal_resolvent A δ (x j) (hreg (-x j))
  obtain ⟨hu, hinv⟩ := systemMatrix_inverse_blocks A z (fun j => (h j).1)
  have hsup : ∀ y : ℝ, ‖resolvent ((-Complex.I) • A) ((δ : ℂ) + Complex.I * y)‖ ≤
      sSup (Set.range fun y : ℝ =>
        ‖resolvent ((-Complex.I) • A) ((δ : ℂ) + Complex.I * y)‖) :=
    fun y => le_csSup hbdd ⟨y, rfl⟩
  change IsUnit (systemMatrix A z).det ∧ ‖(systemMatrix A z)⁻¹‖ ≤ _
  rw [hinv, kreissStrip, mul_div_cancel_left₀ _ hδ.ne']
  refine ⟨hu, blockDiagonal_norm_le _ ((norm_nonneg _).trans (hsup 0)) (fun j => ?_)⟩
  change ‖resolvent A ((x j : ℂ) + Complex.I * δ)‖ ≤ _
  rw [(h j).2]
  exact hsup (-x j)

/-- Solving the sampled system on a product of an ancilla profile and a finite eigenvector
superposition multiplies each eigenvector component by the reciprocal offset from its
eigenvalue in that block. A constant ancilla profile gives the unnormalized solution used
in [AlaseKaruvade2024], Lemmas 3.6 and 4.5. -/
theorem systemMatrix_inverse_mulVec_eigenvector_sum {n a : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin (2 ^ a) → ℂ)
    (hz : ∀ j, IsUnit ((z j • 1 - A).det))
    (eigenvalues : ι → ℂ) (v : ι → Fin n → ℂ) (β : ι → ℂ) (w : Fin (2 ^ a) → ℂ)
    (heig : ∀ l, A *ᵥ v l = eigenvalues l • v l) :
    (systemMatrix A z)⁻¹ *ᵥ (fun p => w p.1 * ∑ l, β l * v l p.2) =
      fun p => w p.1 * ∑ l, β l * (z p.1 - eigenvalues l)⁻¹ * v l p.2 := by
  classical
  rw [(systemMatrix_inverse_blocks A z hz).2]
  have hres j l : resolvent A (z j) *ᵥ v l = (z j - eigenvalues l)⁻¹ • v l := by
    have hshift : (z j • 1 - A) *ᵥ v l = (z j - eigenvalues l) • v l := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_smul]
    have hback : resolvent A (z j) *ᵥ ((z j - eigenvalues l) • v l) = v l := by
      rw [← hshift, Matrix.mulVec_mulVec, Qatlib.Papers.ResolventQPE24.MainResults.Prelude.resolvent,
        Matrix.nonsing_inv_mul _ (hz j), Matrix.one_mulVec]
    by_cases h : z j - eigenvalues l = 0
    · have hv : v l = 0 := by simpa [h] using hback.symm
      simp [hv]
    · calc
        resolvent A (z j) *ᵥ v l = (z j - eigenvalues l)⁻¹ •
            (resolvent A (z j) *ᵥ ((z j - eigenvalues l) • v l)) := by
          rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ h, one_smul]
        _ = _ := by rw [hback]
  funext ⟨j, i⟩
  rw [blockDiagonal_mulVec_apply]
  have hinput : (fun k => w j * ∑ l, β l * v l k) = w j • ∑ l, β l • v l := by
    funext k
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hinput, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp [Matrix.mulVec_smul, hres, Finset.sum_apply, smul_eq_mul, mul_assoc]

end Qatlib.Papers.ResolventQPE24.MainResults.ResolventSystems
