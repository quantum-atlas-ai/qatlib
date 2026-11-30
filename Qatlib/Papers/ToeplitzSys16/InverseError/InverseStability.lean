/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inverse-action stability and reciprocal postselection

The estimates in [WanEtAl2016Toeplitz], §IV, equations (11)–(12), follow from a
bound on the relative perturbation operator `T⁻¹(C − T)`. This norm controls the
actual inverse actions on the common right-hand side. The reciprocal rotation
in §III yields a second bound on its retained Born weight from uniform spectral
endpoints. These results use a supplied operator bound and spectral coordinates.

[Fixed preprint](https://arxiv.org/html/1608.02184v3#S4)
-/

@[expose] public section

open Finset

namespace Qatlib.Papers.ToeplitzSys16.InverseError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A relative operator perturbation of size `η < 1` bounds the relative
inverse-action error by `η / (1 - η)`. -/
theorem inverse_action_error (T C Tinv : E →L[ℝ] E) (b y : E) (η : ℝ)
    (hC : C y = b) (hT : Tinv (T y) = y) (hη : η < 1)
    (hPert : ‖Tinv.comp (C - T)‖ ≤ η) :
    ‖Tinv b - y‖ ≤ (η / (1 - η)) * ‖Tinv b‖ := by
  have h0 : 0 ≤ η := (norm_nonneg _).trans hPert
  have hDifference : (Tinv.comp (C - T)) y = Tinv b - y := by
    simp [hC, hT]
  have hBound : ‖Tinv b - y‖ ≤ η * ‖y‖ := by
    rw [← hDifference]
    exact ((Tinv.comp (C - T)).le_opNorm y).trans (mul_le_mul_of_nonneg_right hPert (norm_nonneg _))
  have hTriangle : ‖y‖ ≤ ‖Tinv b‖ + ‖Tinv b - y‖ := by
    calc
      _ = ‖Tinv b - (Tinv b - y)‖ := congrArg norm (sub_sub_cancel (Tinv b) y).symm
      _ ≤ _ := norm_sub_le _ _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.2 hη)).2
  linarith [mul_le_mul_of_nonneg_left hTriangle h0]

/-- Normalizing two nonzero vectors costs at most twice their relative error
measured against the first vector. -/
theorem normalized_state_error (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hScale : ‖x‖⁻¹ * (1 - ‖x‖ / ‖y‖) = ‖x‖⁻¹ - ‖y‖⁻¹ := by
    field_simp [hnx.ne', hny.ne']
  have hSplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • ((x - y) + (1 - ‖x‖ / ‖y‖) • y) := by
    rw [smul_add, smul_sub, smul_smul, hScale, sub_smul]
    abel
  rw [hSplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnx.le)]
  have hChange : ‖(1 - ‖x‖ / ‖y‖) • y‖ = |‖y‖ - ‖x‖| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ = |(1 - ‖x‖ / ‖y‖) * ‖y‖| := by rw [abs_mul, abs_of_nonneg hny.le]
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hny.ne']
  calc
    _ ≤ ‖x‖⁻¹ * (‖x - y‖ + ‖(1 - ‖x‖ / ‖y‖) • y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hnx.le)
    _ ≤ ‖x‖⁻¹ * (‖x - y‖ + ‖x - y‖) := by
      rw [hChange, abs_sub_comm]
      gcongr
      exact abs_norm_sub_norm_le _ _
    _ = _ := by ring

/-- The nonzero common right-hand side ensures that both normalized inverse
solutions exist. Their distance is at most `2η / (1 - η)`. -/
theorem normalized_inverse_action_error (T C Tinv : E →L[ℝ] E) (b y : E) (η : ℝ)
    (hb : b ≠ 0) (hC : C y = b) (hT : Tinv (T y) = y) (hη : η < 1)
    (hPert : ‖Tinv.comp (C - T)‖ ≤ η) :
    let x := Tinv b
    x ≠ 0 ∧ y ≠ 0 ∧ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * η / (1 - η) := by
  dsimp
  have hRel := inverse_action_error T C Tinv b y η hC hT hη hPert
  have hy : y ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hC.symm)
  have hx : Tinv b ≠ 0 := by
    intro h
    apply hy
    simpa [h] using hRel
  refine ⟨hx, hy, (normalized_state_error _ _ hx hy).trans ?_⟩
  calc
    _ ≤ 2 * ((η / (1 - η)) * ‖Tinv b‖) / ‖Tinv b‖ := by gcongr
    _ = _ := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]
      ring

variable {ι : Type*} [Fintype ι]

/-- The retained Fourier coordinate after the inverse-eigenvalue ancilla rotation. -/
noncomputable def reciprocalAmplitude (m : ℝ) (eigenvalue : ι → ℝ) (b : ι → ℂ) (i : ι) : ℂ :=
  ((m / eigenvalue i : ℝ) : ℂ) * b i

/-- The exact sum of the retained Born weights is bounded below by the squared
ratio between the rotation scale and the largest spectral value and above by one. -/
theorem reciprocal_success_bounds (m L : ℝ) (eigenvalue : ι → ℝ) (b : ι → ℂ)
    (hm : 0 < m) (hLower : ∀ i, m ≤ eigenvalue i) (hUpper : ∀ i, eigenvalue i ≤ L)
    (hb : (∑ i, Complex.normSq (b i)) = 1) :
    (m / L) ^ 2 ≤ (∑ i, Complex.normSq (reciprocalAmplitude m eigenvalue b i)) ∧
    (∑ i, Complex.normSq (reciprocalAmplitude m eigenvalue b i)) ≤ 1 := by
  have hPositive (i : ι) : 0 < eigenvalue i := hm.trans_le (hLower i)
  have hWeight (i : ι) :
      Complex.normSq (reciprocalAmplitude m eigenvalue b i) =
        (m / eigenvalue i) ^ 2 * Complex.normSq (b i) := by
    simp only [reciprocalAmplitude, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  simp_rw [hWeight]
  constructor
  · rw [← mul_one ((m / L) ^ 2), ← hb, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hL : 0 < L := (hPositive i).trans_le (hUpper i)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hm.le hL.le)
        (div_le_div_of_nonneg_left hm.le (hPositive i) (hUpper i)) 2) (Complex.normSq_nonneg _)
  · rw [← hb]
    apply Finset.sum_le_sum
    intro i _
    have hi : m / eigenvalue i ≤ 1 := (div_le_one (hPositive i)).2 (hLower i)
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hm.le (hPositive i).le) hi 2) (Complex.normSq_nonneg (b i))

end Qatlib.Papers.ToeplitzSys16.InverseError
