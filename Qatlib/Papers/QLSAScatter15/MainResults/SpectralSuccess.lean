/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalization of the spectral success branch

[SchererEtAl2017], Eqs. (11)–(13) and footnote 11
([arXiv:1505.06552v2, p. 11](https://arxiv.org/pdf/1505.06552v2#page=11)).
In the orthonormal eigenbasis, the successful controlled rotation multiplies
coefficient `β j` by `C / λ j`. Its squared coefficient mass is the inverse
branch probability. The corresponding unit vector solves the scaled system.
-/

@[expose] public section

namespace Qatlib.Papers.QLSAScatter15.MainResults

variable {ι : Type*} [Fintype ι]

/-- Squared norm of a coefficient vector in an orthonormal eigenbasis. -/
noncomputable def spectralMass (v : ι → ℂ) : ℝ := ∑ j, ‖v j‖ ^ 2

/-- The flag-one part of the inverse rotation, with the prepared input amplitude removed. -/
noncomputable def inverseRotationBranch (C : ℝ) (eig : ι → ℝ) (β : ι → ℂ) : ι → ℂ :=
  fun j => ((C / eig j : ℝ) : ℂ) * β j

private theorem spectral_mass_real_mul (a : ℝ) (v : ι → ℂ) :
    spectralMass (fun j => (a : ℂ) * v j) = a ^ 2 * spectralMass v := by
  unfold spectralMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The squared norm of the inverse rotation is the spectral sum in Eq. (13). -/
theorem inverse_rotation_mass (C : ℝ) (eig : ι → ℝ) (β : ι → ℂ) :
    spectralMass (inverseRotationBranch C eig β) = C ^ 2 * ∑ j, ‖β j‖ ^ 2 / eig j ^ 2 := by
  unfold spectralMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inverseRotationBranch, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  ring

/-- Including the preparation flag multiplies the success probability by its mass. -/
theorem joint_success_mass (a C : ℝ) (eig : ι → ℝ) (β : ι → ℂ) :
    spectralMass (fun j => (a : ℂ) * inverseRotationBranch C eig β j) =
      a ^ 2 * (C ^ 2 * ∑ j, ‖β j‖ ^ 2 / eig j ^ 2) := by
  rw [spectral_mass_real_mul, inverse_rotation_mass]

/-- The unit vector obtained by normalizing the success branch is proportional to `A⁻¹ b`. -/
theorem normalized_inverse_rotation {C : ℝ} (hC : C ≠ 0) (eig : ι → ℝ)
    (heig : ∀ j, eig j ≠ 0) (β : ι → ℂ) (hβ : spectralMass β = 1) :
    let a := Real.sqrt (spectralMass (inverseRotationBranch C eig β))
    ∃ x : ι → ℂ, 0 < a ∧ spectralMass x = 1 ∧
      (∀ j, inverseRotationBranch C eig β j = (a : ℂ) * x j) ∧
      (∀ j, (eig j : ℂ) * x j = ((C / a : ℝ) : ℂ) * β j) := by
  let v := inverseRotationBranch C eig β
  let a := Real.sqrt (spectralMass v)
  have hv : 0 < spectralMass v := by
    have hj : ∃ j, β j ≠ 0 := by
      by_contra! h
      simp [spectralMass, h] at hβ
    obtain ⟨j, hj⟩ := hj
    have hpos : 0 < ‖v j‖ ^ 2 := by
      have hne : v j ≠ 0 := by
        unfold v inverseRotationBranch
        exact mul_ne_zero (by exact_mod_cast div_ne_zero hC (heig j)) hj
      positivity
    exact hpos.trans_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have ha : 0 < a := Real.sqrt_pos.2 hv
  have haz : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let x (j : ι) := ((a⁻¹ : ℝ) : ℂ) * v j
  refine ⟨x, ha, ?_, ?_, ?_⟩
  · change spectralMass (fun j => ((a⁻¹ : ℝ) : ℂ) * v j) = 1
    rw [spectral_mass_real_mul, inv_pow, show a ^ 2 = spectralMass v from Real.sq_sqrt hv.le,
      inv_mul_cancel₀ hv.ne']
  · intro j
    change v j = (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * v j)
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ haz, one_mul]
  · intro j
    have heigz : (eig j : ℂ) ≠ 0 := by exact_mod_cast heig j
    change (eig j : ℂ) * (((a⁻¹ : ℝ) : ℂ) * (((C / eig j : ℝ) : ℂ) * β j)) =
      ((C / a : ℝ) : ℂ) * β j
    push_cast
    field_simp [haz, heigz]

omit [Fintype ι] in
/-- A positive lower spectral bound and `C < λmin` imply the strict rotation guard. -/
theorem inverse_rotation_guard {C minimum : ℝ} (hC₀ : 0 ≤ C) (hC : C < minimum)
    (eig : ι → ℝ) (heig : ∀ j, minimum ≤ |eig j|) (j : ι) : |C / eig j| < 1 := by
  rw [abs_div, abs_of_nonneg hC₀, div_lt_one ((hC₀.trans_lt hC).trans_le (heig j))]
  exact hC.trans_le (heig j)

/-- Squared amplitude bounds from the extremal absolute eigenvalues, as in footnote 11. -/
theorem inverse_rotation_mass_bounds {C minimum maximum : ℝ} (hC : 0 ≤ C) (hm : 0 < minimum)
    (hM : minimum ≤ maximum) (eig : ι → ℝ) (hl : ∀ j, minimum ≤ |eig j|)
    (hu : ∀ j, |eig j| ≤ maximum) (β : ι → ℂ) (hβ : spectralMass β = 1) :
    (C / maximum) ^ 2 ≤ spectralMass (inverseRotationBranch C eig β) ∧
      spectralMass (inverseRotationBranch C eig β) ≤ (C / minimum) ^ 2 := by
  have hterm (j : ι) : ‖inverseRotationBranch C eig β j‖ ^ 2 =
      (C / |eig j|) ^ 2 * ‖β j‖ ^ 2 := by
    rw [inverseRotationBranch, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      abs_div, abs_of_nonneg hC]
  have hlterm (j : ι) : (C / maximum) ^ 2 * ‖β j‖ ^ 2 ≤ ‖inverseRotationBranch C eig β j‖ ^ 2 := by
    rw [hterm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hC (hm.trans_le hM).le)
        (div_le_div_of_nonneg_left hC (hm.trans_le (hl j)) (hu j)) 2) (sq_nonneg _)
  have huterm (j : ι) : ‖inverseRotationBranch C eig β j‖ ^ 2 ≤ (C / minimum) ^ 2 * ‖β j‖ ^ 2 := by
    rw [hterm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hC (abs_nonneg _))
        (div_le_div_of_nonneg_left hC hm (hl j)) 2) (sq_nonneg _)
  have hsuml := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlterm j)
  have hsumu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => huterm j)
  change (∑ j, ‖β j‖ ^ 2) = 1 at hβ
  rw [← Finset.mul_sum, hβ, mul_one] at hsuml hsumu
  exact ⟨hsuml, hsumu⟩

end Qatlib.Papers.QLSAScatter15.MainResults
