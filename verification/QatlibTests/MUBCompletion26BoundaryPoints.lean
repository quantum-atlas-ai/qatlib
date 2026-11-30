/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MUBCompletion26.Completion.Boundary.PhysicalPoints
import Qatlib.Papers.MUBCompletion26.Completion.Boundary.SmallBlocks
import Qatlib.Papers.MUBCompletion26.Completion.Examples.C13Example
import Mathlib.Tactic.NormNum

open Qatlib.Papers.MUBCompletion26.Completion.Boundary
open Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation
open Qatlib.Papers.MUBCompletion26.Completion.Examples
open Matrix
open scoped Matrix BigOperators

noncomputable section

/-! Ordinary `module` consumer checks for the support bound of Lemma 3.2 and the
fixed-point correspondence of Proposition 3.5. The public existence theorem
`appendix_a_c13` uses Tao's matrix. Scaling an extracted witness gives one
matrix satisfying both `FlatUnitary` and `MiddleMinorsNonzero`. -/

/-- The flat unitary `H / √6` attached to a phase Hadamard matrix `H`. -/
def scaledHadamard (H : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((Real.sqrt 6)⁻¹ : ℂ) • H

theorem sqrt6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)

/-- Scaling by `1/√6` turns unit-modulus entries into squared modulus `1/6`. -/
theorem scaledHadamard_normSq {H : Matrix (Fin 6) (Fin 6) ℂ} (h1 : UnitModulusEntries H)
    (i j : Fin 6) : ‖scaledHadamard H i j‖ ^ 2 = (1 : ℝ) / 6 := by
  unfold UnitModulusEntries at h1
  have hc : ‖((Real.sqrt 6 : ℝ) : ℂ)⁻¹‖ = (Real.sqrt 6)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_of_nonneg (inv_nonneg.mpr sqrt6_pos.le)]
  have hH : ‖H i j‖ ^ 2 = (1 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact h1 i j
  simp only [scaledHadamard, Matrix.smul_apply, smul_eq_mul]
  rw [norm_mul, mul_pow, hc, hH, mul_one, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    one_div]

/-- Scaling by `1/√6` turns `H Hᴴ = 6 • 1` into unitarity. -/
theorem scaledHadamard_unitary {H : Matrix (Fin 6) (Fin 6) ℂ} (h2 : PhaseHadamardFlat H) :
    (scaledHadamard H)ᴴ * scaledHadamard H = 1 := by
  unfold PhaseHadamardFlat at h2
  have h6 : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 :=
    by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
  have hsmul : scaledHadamard H * (scaledHadamard H)ᴴ = 1 := by
    have hconj : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hscalar :
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * (6 : ℂ)) = 1 := by
      rw [← mul_assoc, ← pow_two, inv_pow, h6, inv_mul_cancel₀ (by norm_num)]
    simp only [scaledHadamard, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul,
      hconj, smul_smul, h2, hscalar, one_smul]
  exact mul_eq_one_comm.mp hsmul

/-- A phase Hadamard witness chosen from the public existence theorem. -/
def appendixH : Matrix (Fin 6) (Fin 6) ℂ := appendix_a_c13.choose

theorem appendixH_unit : UnitModulusEntries appendixH := appendix_a_c13.choose_spec.1

theorem appendixH_phase : PhaseHadamardFlat appendixH := appendix_a_c13.choose_spec.2.1

theorem appendixH_minors : AllPositionalThreeMinorsNonzero appendixH :=
  appendix_a_c13.choose_spec.2.2

/-- The flat unitary `H / √6` obtained from the chosen witness. -/
def c13Flat : Matrix (Fin 6) (Fin 6) ℂ := scaledHadamard appendixH

theorem c13Flat_flatUnitary : FlatUnitary c13Flat :=
  ⟨fun i j => scaledHadamard_normSq appendixH_unit i j, scaledHadamard_unitary appendixH_phase⟩

/-- The positional `3 × 3` minors of the scaled matrix are nonzero. -/
theorem c13Flat_minors : MiddleMinorsNonzero c13Flat := by
  have hm := appendixH_minors
  unfold AllPositionalThreeMinorsNonzero at hm
  intro e f he hf
  have hr : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt sqrt6_pos))
  have hblock : block3 c13Flat e f = ((Real.sqrt 6)⁻¹ : ℂ) • block3 appendixH e f := by
    funext a b
    simp [block3, c13Flat, scaledHadamard]
  rw [hblock, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ hr) (hm e f he hf)

/-- Left multiplication by the flat unitary is injective. -/
theorem c13Flat_mulVec_injective (y : Vec) (h : c13Flat *ᵥ y = 0) : y = 0 := by
  have hC := c13Flat_flatUnitary.2
  calc y = 1 *ᵥ y := (Matrix.one_mulVec _).symm
    _ = (c13Flatᴴ * c13Flat) *ᵥ y := by rw [← hC]
    _ = c13Flatᴴ *ᵥ (c13Flat *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = c13Flatᴴ *ᵥ (0 : Vec) := by rw [h]
    _ = 0 := Matrix.mulVec_zero _

/-- The representative-level correspondence on the chosen flat unitary. -/
example :
    (∀ z w : Vec, IsConjFixed c13Flat z w → z 0 * w 0 ≠ 0) ∧
    (∀ z w : Vec, IsConjFixed c13Flat z w →
        ∃ q : Vec, CommonUnbiasedRay c13Flat q ∧ projRel q z ∧ projRel (starVec q) w) ∧
    (∀ q : Vec, CommonUnbiasedRay c13Flat q → IsConjFixed c13Flat q (starVec q)) :=
  prop_3_5 c13Flat c13Flat_flatUnitary

/-- The support bound of Lemma 3.2 holds for every nonzero vector on the same matrix. -/
example (y : Vec) (hy : y ≠ 0) :
    6 ≤ (support (c13Flat *ᵥ y)).card + (support y).card :=
  support_card_add_ge c13Flat c13Flat_flatUnitary c13Flat_minors y hy
    (fun h => hy (c13Flat_mulVec_injective y h))

/-- In the equality case the support sizes are `(4, 2)` or `(2, 4)`. -/
example (y : Vec) (hy : y ≠ 0) (hsum : (support (c13Flat *ᵥ y)).card + (support y).card = 6) :
    ((support (c13Flat *ᵥ y)).card = 4 ∧ (support y).card = 2) ∨
      ((support (c13Flat *ᵥ y)).card = 2 ∧ (support y).card = 4) :=
  support_eq_cases c13Flat c13Flat_flatUnitary c13Flat_minors y hy
    (fun h => hy (c13Flat_mulVec_injective y h)) hsum

/-- The sum identity (3.2) on the concrete matrix. -/
example (z w : Vec) :
    (∑ i, z i * w i) = ∑ j, (c13Flatᴴ *ᵥ z) j * (c13Flatᵀ *ᵥ w) j :=
  sum_z_mul_eq_sum_v_mul c13Flat c13Flat_flatUnitary z w

/-- Conjugation-fixed pairs `(q, conj q)` for common-unbiased rays. -/
example (q : Vec) (hq : CommonUnbiasedRay c13Flat q) :
    IsConjFixed c13Flat q (starVec q) :=
  (prop_3_5 c13Flat c13Flat_flatUnitary).2.2 q hq

/-- The definitions unfold for an ordinary module consumer. -/
example (z : Vec) : starVec z 0 = star (z 0) := rfl

example (C : Matrix (Fin 6) (Fin 6) ℂ) (e f : Fin 3 → Fin 6) (a b : Fin 3) :
    block3 C e f a b = C (e a) (f b) := rfl

/-- Support of a concrete vector. -/
example : support (fun i => if i = 0 then (1 : ℂ) else 0) = {0} := by
  ext i
  simp [support]

/-- Projective equivalence is reflexive on a concrete vector. -/
example : projRel (fun _ => (1 : ℂ)) (fun _ => 1) := projRel_refl _

end
