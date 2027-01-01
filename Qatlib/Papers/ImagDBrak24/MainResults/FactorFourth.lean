/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.FactorControl

/-!
# Recovering the DB-QITE fourth-derivative estimate

The three real products in Eq. (185) of arXiv:2412.04554v2 have
ground contributions F², −F² and F². These cancel with coefficients
2, 8 and 6. Bounding the remaining terms recovers Eq. (196) under
the original hypotheses, without the estimate in Eq. (192).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FactorFourth

open Matrix GroundFactor FactorBound FactorProduct FactorControl
open scoped Matrix.Norms.L2Operator ComplexConjugate

private theorem square (w : ℝ) (n : ℕ) (t : ℝ) :
    ((w:ℂ) * phase n t * conj ((w:ℂ) * phase n t)).re = w^2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, norm_phase,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem cycle (t : ℝ) : phase 4 t = phase 0 t ∧ phase 3 t = -phase 1 t := by
  norm_num [phase, show (4:ℕ) = 2*2 from rfl, show (3:ℕ) = 2+1 from rfl,
    pow_succ, pow_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lam : ι → ℝ} {z : ι} {Δ : ℝ} {ψ : ι → ℂ} {t : ℝ}

/-- Deviation of the real products from their respective pure-phase values. -/
theorem deviations (hg : DBQITEGround lam z Δ) (hψ : IsState ψ)
    (ht : |t| * ‖diagHam lam‖ ≤ 1) :
    let R := ‖diagHam lam‖
    let F := weight ψ z
    |entry lam ψ 0 4 t - F^2| ≤ 20 * (1-F) * R^3 ∧
    |entry lam ψ 1 3 t + F^2| ≤ 12 * (1-F) * R^3 ∧
    |entry lam ψ 2 2 t - F^2| ≤ 12 * (1-F) * R^3 := by
  intro R F
  have h₀ := centered hg hψ ht 0 4
  have h₁ := centered hg hψ ht 1 3
  have h₂ := centered hg hψ ht 2 2
  have hh : (((F:ℂ)*phase 1 t) * conj ((F:ℂ)*phase 3 t)).re = -F^2 := by
    rw [(cycle t).2, mul_neg, map_neg, mul_neg, Complex.neg_re, square]
  change |entry lam ψ 1 3 t - (((F:ℂ)*phase 1 t) * conj ((F:ℂ)*phase 3 t)).re| ≤
    (1-F) * (scale R 1 + 1) * scale R 3 at h₁
  rw [hh, sub_neg_eq_add] at h₁
  simp only [(cycle t).1, square] at h₀
  simp only [square] at h₂
  have hr : 1 ≤ R := hg.radius
  have hw : 0 ≤ 1-F := sub_nonneg.mpr (weight_le_one hψ z)
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr (by decide : 2 ≤ (3:ℕ))) hw
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr (by decide : 1 ≤ (3:ℕ))) hw
  refine ⟨h₀.trans_eq ?_,h₁.trans ?_,h₂.trans ?_⟩
  · unfold R F
    norm_num [scale]
    ring
  · norm_num [scale]
    linarith only [hs]
  · unfold R F at *
    norm_num [scale]
    linarith only [hs,hl]

/-- Quantitative bound after the pure-phase cancellation in Eq. (185). -/
theorem centered_bound (hg : DBQITEGround lam z Δ) (hψ : IsState ψ)
    (ht : |t| * ‖diagHam lam‖ ≤ 1) :
    |iteratedDeriv 4 (gain lam ψ) t| ≤ 208 * (1-weight ψ z) * ‖diagHam lam‖^3 := by
  obtain ⟨h₀,h₁,h₂⟩ := deviations hg hψ ht
  rw [fourth]
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith only [h₀,h₁,h₂]

/-- Equation (196) holds on the required interval for every input state. -/
theorem equation196 (hg : DBQITEGround lam z Δ) (hψ : IsState ψ)
    (ht : |t| * ‖diagHam lam‖ ≤ 1) :
    |iteratedDeriv 4 (gain lam ψ) t| ≤
      288 * (1-fidelity (basisVec z) ψ) * ‖diagHam lam‖^3 := by
  rw [fidelity_basisVec]
  have h := weight_le_one hψ z
  exact (centered_bound hg hψ ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (sub_nonneg.mpr h)) (by positivity))

/-- The complete Taylor interval for the gap-calibrated step meets the
radius condition, including every possible point of the remainder. -/
theorem on_step (hg : DBQITEGround lam z Δ) (hψ : IsState ψ)
    (ht : t ∈ Set.Icc 0 (Real.sqrt (dbqiteGapStep lam Δ))) :
    |iteratedDeriv 4 (gain lam ψ) t| ≤
      288 * (1-fidelity (basisVec z) ψ) * ‖diagHam lam‖^3 := by
  apply equation196 hg hψ
  rw [abs_of_nonneg ht.1]
  refine (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt hg.step_pos.le,one_pow]
  exact hg.step_bound.trans (by norm_num)

end Qatlib.Papers.ImagDBrak24.MainResults.FactorFourth
