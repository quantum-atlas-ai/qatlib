/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability

@[expose] public section

open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LayerStrippingCertifiedStability.CertLayerStrip

/-!
# Certified phase stripping and stability of phase retrieval

Regression checks consuming the certified phase-retrieval construction `certified_phase_recovery_cost_and_error_bound`.

Single-element instance: take the true phase list `γtrue = [1/2]` (length `n = 1`); the leading
coefficient of its NLFT image is the positive real `(√(5/4))⁻¹`, satisfying the divisor
certificate `1/2 ≤ ‖A₀.coeff 0‖`. On this input we build a one-step exactly certified run (the
readout and rotation deviations are identically zero, hence within any `0 ≤ η` bound), verifying
the `certified_phase_recovery_cost_and_error_bound` conclusion: the certified operation count is `4 * 1 ^ 2 + 12 * 1 = 16`, and each
readout deviates from the true phase by no more than the explicit recurrence `certPhaseBound`.

Two-element instance `certified_stripping_two_phases`: take the true phase list `γtrue = [1/2, 1/2]`
(length `n = 2`); the NLFT image is the rational-coefficient pair `A₀ = C(4/5) - C(1/5)·X`,
`B₀ = C(2/5) + C(2/5)·X`; one stripping step returns exactly the image of `[1/2]`, and two
steps reach the fixed point `(1, 0)`. Both step divisor certificates are nondegenerate
(`1/2 ≤ 4/5` and `1/2 ≤ (√(5/4))⁻¹`), the uniform magnitude bound is `M = 1`, and the certified
operation count is `4 * 2 ^ 2 + 12 * 2 = 40`.

Three-element instance `certified_stripping_three_phases`: take the true phase list
`γtrue = [1/2, 1/2, 1/2]` (length `n = 3`); the NLFT image is
`regM·(4/5 − 2/5·X − 1/5·X²)` and `regM·(2/5 + 3/10·X + 2/5·X²)`
(with `regM = (√(5/4))⁻¹`, `regM² = 4/5`); three stripping steps return in turn the images of
`[1/2, 1/2]` and `[1/2]`, then the fixed point `(1, 0)`. All three divisor certificates are
nondegenerate (`(4/5)·regC`, `4/5`, and `regC`, where `regC² = 4/5` gives `regC ≥ 5/8`), the
uniform magnitude bound is `M = 1`, and the certified operation count is
`4 * 3 ^ 2 + 12 * 3 = 72`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QatlibTests.CertifiedPhaseStrippingRegression


/-! ## NLFT image and divisor certificates of the single-element phase list -/

/-- The normalizing constant of the single-element phase list `[1/2]`. -/
private noncomputable def regC : ℝ := (Real.sqrt (1 + Complex.normSq ((1 / 2 : ℂ))))⁻¹

/-- Squared norm of the single-entry list `[1/2]`: `1/4`. -/
private theorem regNSq : Complex.normSq ((1 / 2 : ℂ)) = 1 / 4 := by
  norm_num [Complex.normSq]

private theorem regC_pos : 0 < regC := by
  rw [regC, regNSq]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

private theorem regC_le_one : regC ≤ 1 := by
  rw [regC, regNSq]
  exact (inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    (Real.one_le_sqrt.mpr (by norm_num))

/-- Divisor certificate: `1/2 ≤ regC`. -/
private theorem regC_half : 1 / 2 ≤ regC := by
  rw [regC, regNSq]
  have hpos : (0 : ℝ) < Real.sqrt (1 + 1 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have hle : Real.sqrt (1 + 1 / 4) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith

/-- The first NLFT component of the single-entry list `[1/2]` is the constant polynomial
`C regC`. -/
private theorem regA0eq : (nlftSU2 [(1 / 2 : ℂ)]).1 = Polynomial.C (regC : ℂ) := by
  simp only [nlftSU2, Algebra.smul_def, Polynomial.algebraMap_eq]
  rw [mul_zero, mul_zero, sub_zero, mul_one]
  rfl

/-- The second NLFT component of the single-entry list `[1/2]` is the constant polynomial
`C (regC * 1/2)`. -/
private theorem regB0eq : (nlftSU2 [(1 / 2 : ℂ)]).2
    = Polynomial.C ((regC : ℂ) * (1 / 2 : ℂ)) := by
  simp only [nlftSU2, Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]
  rw [mul_zero, zero_add, ← Polynomial.C_mul]
  rfl

private theorem regA0_coeff0 : (nlftSU2 [(1 / 2 : ℂ)]).1.coeff 0 = (regC : ℂ) := by
  rw [regA0eq]
  simp

private theorem regB0_coeff0 : (nlftSU2 [(1 / 2 : ℂ)]).2.coeff 0
    = (regC : ℂ) * (1 / 2 : ℂ) := by
  rw [regB0eq]
  simp

/-- Exact readout: the second leading coefficient divided by the first equals the true phase
`1/2`. -/
private theorem regReadout :
    (nlftSU2 [(1 / 2 : ℂ)]).2.coeff 0 / (nlftSU2 [(1 / 2 : ℂ)]).1.coeff 0 = 1 / 2 := by
  have hc : ((regC : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast regC_pos.ne'
  rw [regA0_coeff0, regB0_coeff0, mul_div_cancel_left₀ _ hc]

private theorem regA0_bound : ∀ i, ‖(nlftSU2 [(1 / 2 : ℂ)]).1.coeff i‖ ≤ 1 := by
  intro i
  rw [regA0eq, Polynomial.coeff_C]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg regC_pos.le]
    exact regC_le_one
  · rw [ite_eq_right hi]
    simp

private theorem regB0_bound : ∀ i, ‖(nlftSU2 [(1 / 2 : ℂ)]).2.coeff i‖ ≤ 1 := by
  intro i
  rw [regB0eq, Polynomial.coeff_C]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg regC_pos.le]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc (regC : ℝ) * (1 / 2) ≤ 1 * (1 / 2) :=
          mul_le_mul_of_nonneg_right regC_le_one (by norm_num)
      _ ≤ 1 := by norm_num
  · rw [ite_eq_right hi]
    simp

/-! ## A one-step exactly certified run -/

private theorem regReadOK :
    ‖(1 / 2 : ℂ) - (nlftSU2 [(1 / 2 : ℂ)]).2.coeff 0
      / (nlftSU2 [(1 / 2 : ℂ)]).1.coeff 0‖ ≤ 1 / 2 := by
  rw [regReadout]
  simp

private theorem regRotAOK : ∀ i,
    ‖(certRefA (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i
      - (certRefA (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i‖
      ≤ 1 / 2 := by
  intro i
  simp

private theorem regRotBOK : ∀ i,
    ‖(certRefB (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i
      - (certRefB (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i‖
      ≤ 1 / 2 := by
  intro i
  simp

private theorem regDivOK :
    1 / 2 ≤ ‖(nlftSU2 [(1 / 2 : ℂ)]).1.coeff 0‖ := by
  rw [regA0_coeff0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg regC_pos.le]
  exact regC_half

/-- A one-step exactly certified run on the single-element phase list (readout and rotations
use exact arithmetic). -/
private noncomputable def regRun : CertLayerStrip (1 / 2 : ℝ) (1 / 2 : ℝ)
    (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 :=
  CertLayerStrip.more (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2
    ⟨(1 / 2 : ℂ),
      certRefA (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2,
      certRefB (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2,
      regReadOK, regRotAOK, regRotBOK⟩
    regDivOK
    (CertLayerStrip.stop _ _)

private theorem regSteps : regRun.certSteps = 1 := rfl

/-! ## Applying `certified_phase_recovery_cost_and_error_bound` to the single-element list -/

/-- Instance of `certified_phase_recovery_cost_and_error_bound` on the single-element phase list `[1/2]`: the certified operation
count is `4 * 1 ^ 2 + 12 * 1`, and the readout error is bounded by the explicit recurrence
`certPhaseBound`. -/
private theorem certified_stripping_one_phase :
    regRun.certOps = 4 * 1 ^ 2 + 12 * 1
      ∧ ∀ k < 1, ‖regRun.certGammas.getD k 0 - [(1 / 2 : ℂ)].getD k 0‖
          ≤ certPhaseBound (1 / 2 : ℝ) (1 / 2 : ℝ) 2 0 k := by
  have hγh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  refine certified_phase_recovery_cost_and_error_bound (1 / 2 : ℝ) (1 / 2 : ℝ) 2 0 (by norm_num)
    [(1 / 2 : ℂ)] 1 (by simp) (by norm_num)
    (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 regRun
    regSteps
    (fun i => ⟨by simp, by simp⟩)
    ?_ ?_
  · intro k hk
    rw [regSteps] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact regDivOK
  · intro k hk i
    rw [regSteps] at hk
    match k, hk with
    | 0, _ =>
      exact ⟨le_trans (regA0_bound i) (by norm_num), le_trans (regB0_bound i) (by norm_num),
        le_trans (regA0_bound i) (by norm_num), le_trans (regB0_bound i) (by norm_num)⟩
    | 1, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hb := certRefA_coeff_norm_le (1 / 2 : ℂ)
          (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 i
        rw [hγh] at hb
        have hA := regA0_bound i
        have hB := regB0_bound i
        calc ‖(regRun.certPairAt 1).1.coeff i‖
            = ‖(certRefA (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1
                (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i‖ := rfl
          _ ≤ ‖(nlftSU2 [(1 / 2 : ℂ)]).1.coeff i‖
              + (1 / 2 : ℝ) * ‖(nlftSU2 [(1 / 2 : ℂ)]).2.coeff i‖ := hb
          _ ≤ 2 := by nlinarith
      · have hb := certRefB_coeff_norm_le (1 / 2 : ℂ)
          (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 i
        rw [hγh] at hb
        have hA := regA0_bound (i + 1)
        have hB := regB0_bound (i + 1)
        calc ‖(regRun.certPairAt 1).2.coeff i‖
            = ‖(certRefB (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1
                (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i‖ := rfl
          _ ≤ ‖(nlftSU2 [(1 / 2 : ℂ)]).2.coeff (i + 1)‖
              + (1 / 2 : ℝ) * ‖(nlftSU2 [(1 / 2 : ℂ)]).1.coeff (i + 1)‖ := hb
          _ ≤ 2 := by nlinarith
      · have hb := certRefA_coeff_norm_le (1 / 2 : ℂ)
          (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 i
        rw [hγh] at hb
        have hA := regA0_bound i
        have hB := regB0_bound i
        calc ‖(idealPair (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 1).1.coeff i‖
            = ‖((layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ)]).1
                (nlftSU2 [(1 / 2 : ℂ)]).2).2.1).coeff i‖ := rfl
          _ = ‖(certRefA (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1
                (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i‖ := by
                rw [← certRefA_eq_step, regReadout]
          _ ≤ ‖(nlftSU2 [(1 / 2 : ℂ)]).1.coeff i‖
              + (1 / 2 : ℝ) * ‖(nlftSU2 [(1 / 2 : ℂ)]).2.coeff i‖ := hb
          _ ≤ 2 := by nlinarith
      · have hb := certRefB_coeff_norm_le (1 / 2 : ℂ)
          (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 i
        rw [hγh] at hb
        have hA := regA0_bound (i + 1)
        have hB := regB0_bound (i + 1)
        calc ‖(idealPair (nlftSU2 [(1 / 2 : ℂ)]).1 (nlftSU2 [(1 / 2 : ℂ)]).2 1).2.coeff i‖
            = ‖((layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ)]).1
                (nlftSU2 [(1 / 2 : ℂ)]).2).2.2).coeff i‖ := rfl
          _ = ‖(certRefB (1 / 2 : ℂ) (nlftSU2 [(1 / 2 : ℂ)]).1
                (nlftSU2 [(1 / 2 : ℂ)]).2).coeff i‖ := by
                rw [← certRefB_eq_step, regReadout]
          _ ≤ ‖(nlftSU2 [(1 / 2 : ℂ)]).2.coeff (i + 1)‖
              + (1 / 2 : ℝ) * ‖(nlftSU2 [(1 / 2 : ℂ)]).1.coeff (i + 1)‖ := hb
          _ ≤ 2 := by nlinarith

/-- The certified operation count on the single-element instance, numerically: `16`. -/
example : regRun.certOps = 16 := by
  have h := certified_stripping_one_phase.1
  rw [h]
  norm_num

/-! ## The two-element phase list [1/2, 1/2]: a nondegenerate instance -/

private noncomputable def regM : ℂ := ((regC : ℝ) : ℂ)

private theorem regM_ne_zero : regM ≠ 0 := by
  intro h
  exact regC_pos.ne' (Complex.ofReal_eq_zero.mp h)

private theorem regC_sq : (regC : ℝ) ^ 2 = 4 / 5 := by
  rw [regC, regNSq, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 1 / 4)]
  norm_num

private theorem regM_sq : regM * regM = 4 / 5 := by
  rw [regM, ← Complex.ofReal_mul,
    show (regC : ℝ) * regC = (regC : ℝ) ^ 2 from by ring, regC_sq]
  push_cast
  norm_num

private theorem regM_norm_le_one : ‖regM‖ ≤ 1 := by
  rw [regM, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg regC_pos.le]
  exact regC_le_one

private theorem regLayerC_half : layerC ((1 / 2 : ℂ)) = regM := rfl

private theorem regConjHalf : starRingEnd ℂ ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
  simp [map_ofNat]

/-- First component of the NLFT image of the two-element phase list `[1/2, 1/2]`. -/
private noncomputable def regA2 : Polynomial ℂ :=
  Polynomial.C ((4 / 5 : ℂ)) - Polynomial.C ((1 / 5 : ℂ)) * Polynomial.X

/-- Second component of the NLFT image of the two-element phase list `[1/2, 1/2]`. -/
private noncomputable def regB2 : Polynomial ℂ :=
  Polynomial.C ((2 / 5 : ℂ)) + Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X

private theorem regA2_coeff (i : ℕ) :
    regA2.coeff i = if i = 0 then (4 / 5 : ℂ) else if i = 1 then -(1 / 5 : ℂ) else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp [regA2, Polynomial.coeff_X]
  · by_cases hi' : i = 1
    · subst hi'
      simp [regA2]
    · have hi2 : ¬(1 = i) := fun h => hi' h.symm
      simp [regA2, Polynomial.coeff_X, Polynomial.coeff_C, hi, hi', hi2]

private theorem regB2_coeff (i : ℕ) :
    regB2.coeff i = if i = 0 then (2 / 5 : ℂ) else if i = 1 then (2 / 5 : ℂ) else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp [regB2, Polynomial.coeff_X]
  · by_cases hi' : i = 1
    · subst hi'
      simp [regB2]
    · have hi2 : ¬(1 = i) := fun h => hi' h.symm
      simp [regB2, Polynomial.coeff_X, Polynomial.coeff_C, hi, hi', hi2]

private theorem regA2_coeff_norm_le_one (i : ℕ) : ‖regA2.coeff i‖ ≤ 1 := by
  rw [regA2_coeff]
  by_cases hi : i = 0
  · simp [hi]
    norm_num
  · by_cases hi' : i = 1
    · simp [hi']
      norm_num
    · simp [hi, hi']

private theorem regB2_coeff_norm_le_one (i : ℕ) : ‖regB2.coeff i‖ ≤ 1 := by
  rw [regB2_coeff]
  by_cases hi : i = 0
  · simp [hi]
    norm_num
  · by_cases hi' : i = 1
    · simp [hi']
      norm_num
    · simp [hi, hi']

/-- The NLFT image of the two-element list `[1/2, 1/2]`: `C(4/5) - C(1/5)·X` and
`C(2/5) + C(2/5)·X` (all coefficients rational). -/
private theorem regNLFT2_fst : (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 = regA2 := by
  have hpair0 : nlftSU2 [(1 / 2 : ℂ), 1 / 2]
      = (regM • ((nlftSU2 [(1 / 2 : ℂ)]).1
            - (starRingEnd ℂ ((1 / 2 : ℂ)))
              • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ)]).2)),
          regM • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ)]).2
            + (1 / 2 : ℂ) • (nlftSU2 [(1 / 2 : ℂ)]).1)) := rfl
  rw [regA0eq, regB0eq] at hpair0
  rw [hpair0]
  dsimp only
  rw [regConjHalf, show ((regC : ℝ) : ℂ) = regM from rfl, Polynomial.X_mul_C]
  ext i
  by_cases hi : i = 0
  · subst hi
    have e1 : (Polynomial.C regM).coeff 0 = regM := by simp
    have e2 : (Polynomial.C (regM * (1 / 2 : ℂ)) * Polynomial.X).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
    simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub, e1, e2,
      mul_zero, sub_zero, regA2_coeff]
    exact regM_sq
  · by_cases hi' : i = 1
    · subst hi'
      have e1 : (Polynomial.C regM).coeff 1 = 0 := by simp
      have e2 : (Polynomial.C (regM * (1 / 2 : ℂ)) * Polynomial.X).coeff 1
          = regM * (1 / 2 : ℂ) := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub, e1, e2,
        zero_sub, regA2_coeff, ite_eq_right (by norm_num : ¬(1 : ℕ) = 0), ite_true]
      linear_combination (-1 / 4) * regM_sq
    · have e1 : (Polynomial.C regM).coeff i = 0 := by
        rw [Polynomial.coeff_C, ite_eq_right hi]
      have hi2 : ¬(1 = i) := fun h => hi' h.symm
      have e2 : (Polynomial.C (regM * (1 / 2 : ℂ)) * Polynomial.X).coeff i = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right hi2, mul_zero]
      simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub, e1, e2,
        mul_zero, sub_zero, mul_zero, regA2_coeff, ite_eq_right hi, ite_eq_right hi']

private theorem regNLFT2_snd : (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 = regB2 := by
  have hpair0 : nlftSU2 [(1 / 2 : ℂ), 1 / 2]
      = (regM • ((nlftSU2 [(1 / 2 : ℂ)]).1
            - (starRingEnd ℂ ((1 / 2 : ℂ)))
              • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ)]).2)),
          regM • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ)]).2
            + (1 / 2 : ℂ) • (nlftSU2 [(1 / 2 : ℂ)]).1)) := rfl
  rw [regA0eq, regB0eq] at hpair0
  rw [hpair0]
  dsimp only
  rw [show ((regC : ℝ) : ℂ) = regM from rfl, Polynomial.X_mul_C]
  ext i
  by_cases hi : i = 0
  · subst hi
    have e1 : (Polynomial.C (regM * (1 / 2 : ℂ)) * Polynomial.X).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
    have e2 : (Polynomial.C regM).coeff 0 = regM := by simp
    simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add, e1, e2,
      zero_add, regB2_coeff, ite_true, ite_false, zero_ne_one]
    linear_combination (1 / 2) * regM_sq
  · by_cases hi' : i = 1
    · subst hi'
      have e1 : (Polynomial.C (regM * (1 / 2 : ℂ)) * Polynomial.X).coeff 1
          = regM * (1 / 2 : ℂ) := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      have e2 : (Polynomial.C regM).coeff 1 = 0 := by simp
      simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add, e1, e2,
        regB2_coeff, ite_eq_right (by norm_num : ¬(1 : ℕ) = 0), ite_true]
      linear_combination (1 / 2) * regM_sq
    · have hi2 : ¬(1 = i) := fun h => hi' h.symm
      have e1 : (Polynomial.C (regM * (1 / 2 : ℂ)) * Polynomial.X).coeff i = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right hi2, mul_zero]
      have e2 : (Polynomial.C regM).coeff i = 0 := by
        rw [Polynomial.coeff_C, ite_eq_right hi]
      simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add, e1, e2,
        mul_zero, add_zero, mul_zero, regB2_coeff, ite_eq_right hi, ite_eq_right hi']

private theorem regReadout2 :
    regB2.coeff 0 / regA2.coeff 0 = (1 / 2 : ℂ) := by
  rw [regA2_coeff, regB2_coeff]
  norm_num

/-- One-step exact rotation identity: at readout `1/2`, `(A₀, B₀)` rotates to the image of
`[1/2]`. -/
private theorem regRot2A :
    certRefA ((1 / 2 : ℂ)) regA2 regB2 = Polynomial.C regM := by
  rw [certRefA, regConjHalf, regLayerC_half]
  have hsum : regA2 + (1 / 2 : ℂ) • regB2 = Polynomial.C (1 : ℂ) := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
        regA2_coeff, regB2_coeff, Polynomial.coeff_C]
      norm_num
    · by_cases hi' : i = 1
      · subst hi'
        simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
          regA2_coeff, regB2_coeff, Polynomial.coeff_C]
        norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
          regA2_coeff, regB2_coeff, Polynomial.coeff_C, hi, hi', ite_false,
          mul_zero, zero_add]
  rw [hsum]
  simp [Algebra.smul_def, Polynomial.algebraMap_eq]

private theorem regRot2B :
    certRefB ((1 / 2 : ℂ)) regA2 regB2 = Polynomial.C (regM * (1 / 2 : ℂ)) := by
  rw [certRefB, regLayerC_half]
  have hdiv : (regB2 - (1 / 2 : ℂ) • regA2).divX = Polynomial.C ((1 / 2 : ℂ)) := by
    ext i
    rw [Polynomial.coeff_divX, Polynomial.coeff_C]
    by_cases hi : i = 0
    · subst hi
      simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
        regA2_coeff, regB2_coeff]
      norm_num
    · by_cases hi' : i = 1
      · subst hi'
        simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
          regA2_coeff, regB2_coeff]
        norm_num
      · have h3 : ¬(i + 1 = 0) := Nat.succ_ne_zero i
        have h4 : ¬(i + 1 = 1) := by omega
        simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
          regA2_coeff, regB2_coeff, h3, h4, hi, ite_false, mul_zero, sub_zero]
  rw [hdiv]
  simp [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_mul]

/-- Second-step exact rotation identity: the image of `[1/2]` rotates to the fixed point
`(1, 0)`. -/
private theorem regRot1A :
    certRefA ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ)))
      = Polynomial.C (1 : ℂ) := by
  rw [certRefA, regConjHalf, regLayerC_half]
  have key : regM * regM + regM * (1 / 2 * (regM * (1 / 2))) = 1 := by
    linear_combination (5 / 4) * regM_sq
  simp only [Algebra.smul_def, Polynomial.algebraMap_eq, mul_add, ← Polynomial.C_mul,
    ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]
  rw [key]

private theorem regRot1B :
    certRefB ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ)))
      = 0 := by
  rw [certRefB, regLayerC_half]
  have hz : Polynomial.C (regM * (1 / 2 : ℂ)) - (1 / 2 : ℂ) • Polynomial.C regM = 0 := by
    rw [sub_eq_zero, Algebra.smul_def, Polynomial.algebraMap_eq, ← Polynomial.C_mul]
    exact congrArg Polynomial.C (by ring)
  rw [hz]
  simp

/-! ## The two-step exactly certified run -/

private theorem regRot2AOK : ∀ i,
    ‖(Polynomial.C regM).coeff i
      - (certRefA ((1 / 2 : ℂ)) regA2 regB2).coeff i‖ ≤ 1 / 2 := by
  intro i
  rw [regRot2A]
  simp

private theorem regRot2BOK : ∀ i,
    ‖(Polynomial.C (regM * (1 / 2 : ℂ))).coeff i
      - (certRefB ((1 / 2 : ℂ)) regA2 regB2).coeff i‖ ≤ 1 / 2 := by
  intro i
  rw [regRot2B]
  simp

private theorem regReadOK1 :
    ‖(1 / 2 : ℂ)
      - (Polynomial.C (regM * (1 / 2 : ℂ))).coeff 0 / (Polynomial.C regM).coeff 0‖
      ≤ 1 / 2 := by
  rw [show (Polynomial.C (regM * (1 / 2 : ℂ))).coeff 0 = regM * (1 / 2 : ℂ) from by simp,
    show (Polynomial.C regM).coeff 0 = regM from by simp,
    mul_div_cancel_left₀ _ regM_ne_zero]
  simp

private theorem regRot1AOK : ∀ i,
    ‖(certRefA ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i
      - (certRefA ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i‖
      ≤ 1 / 2 := by
  intro i
  simp

private theorem regRot1BOK : ∀ i,
    ‖(certRefB ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i
      - (certRefB ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i‖
      ≤ 1 / 2 := by
  intro i
  simp

private theorem regDivOK2 : 1 / 2 ≤ ‖regA2.coeff 0‖ := by
  rw [regA2_coeff]
  norm_num

private theorem regDivOK1 : 1 / 2 ≤ ‖(Polynomial.C regM).coeff 0‖ := by
  have e : (Polynomial.C regM).coeff 0 = regM := by simp
  rw [e, regM, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg regC_pos.le]
  exact regC_half

private theorem regReadOK2' :
    ‖(1 / 2 : ℂ) - (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2.coeff 0
      / (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1.coeff 0‖ ≤ 1 / 2 := by
  rw [regNLFT2_fst, regNLFT2_snd, regReadout2]
  simp

private theorem regRot2AOK' : ∀ i,
    ‖(Polynomial.C regM).coeff i
      - (certRefA ((1 / 2 : ℂ)) (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).coeff i‖ ≤ 1 / 2 := by
  intro i
  have h := regRot2AOK i
  rw [regNLFT2_fst, regNLFT2_snd]
  exact h

private theorem regRot2BOK' : ∀ i,
    ‖(Polynomial.C (regM * (1 / 2 : ℂ))).coeff i
      - (certRefB ((1 / 2 : ℂ)) (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).coeff i‖ ≤ 1 / 2 := by
  intro i
  have h := regRot2BOK i
  rw [regNLFT2_fst, regNLFT2_snd]
  exact h

private theorem regDivOK2' : 1 / 2 ≤ ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1.coeff 0‖ := by
  rw [regNLFT2_fst]
  exact regDivOK2

/-- A two-step exactly certified run on the two-element phase list (both step divisor
certificates are nondegenerate at `1/2`). -/
private noncomputable def regRun2 : CertLayerStrip (1 / 2 : ℝ) (1 / 2 : ℝ)
    (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 :=
  CertLayerStrip.more _ _
    ⟨(1 / 2 : ℂ), Polynomial.C regM, Polynomial.C (regM * (1 / 2 : ℂ)),
      regReadOK2', regRot2AOK', regRot2BOK'⟩
    regDivOK2'
    (CertLayerStrip.more _ _
      ⟨(1 / 2 : ℂ),
        certRefA ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ))),
        certRefB ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ))),
        regReadOK1, regRot1AOK, regRot1BOK⟩
      regDivOK1
      (CertLayerStrip.stop _ _))

private theorem regSteps2 : regRun2.certSteps = 2 := rfl

/-! ## Applying `certified_phase_recovery_cost_and_error_bound` to the two-element list -/

/-- The ideal intermediate pairs after steps 1 and 2: after one step the image of `[1/2]`,
after two steps the fixed point. -/
private theorem regIdeal1 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 1).1
      = (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.1 := rfl

private theorem regIdeal1' :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 1).2
      = (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.2 := rfl

private theorem regIdeal2 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 2).1
      = (layerStripStepSU2 (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
            (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.1
          (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
            (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.2).2.1 := rfl

private theorem regIdeal2' :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 2).2
      = (layerStripStepSU2 (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
            (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.1
          (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
            (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.2).2.2 := rfl

private theorem regCM_coeff_norm_le_one (i : ℕ) :
    ‖(Polynomial.C regM).coeff i‖ ≤ 1 := by
  by_cases hi : i = 0
  · subst hi
    have e : (Polynomial.C regM).coeff 0 = regM := by simp
    rw [e]
    exact regM_norm_le_one
  · rw [Polynomial.coeff_C, ite_eq_right hi]
    simp

private theorem regCMhalf_coeff_norm_le_one (i : ℕ) :
    ‖(Polynomial.C (regM * (1 / 2 : ℂ))).coeff i‖ ≤ 1 := by
  by_cases hi : i = 0
  · subst hi
    have e : (Polynomial.C (regM * (1 / 2 : ℂ))).coeff 0 = regM * (1 / 2 : ℂ) := by
      simp
    rw [e, Complex.norm_mul]
    have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h]
    calc ‖regM‖ * (1 / 2 : ℝ) ≤ 1 * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right regM_norm_le_one (by norm_num)
      _ ≤ 1 := by norm_num
  · rw [Polynomial.coeff_C, ite_eq_right hi]
    simp

private theorem regC1_coeff_norm_le_one (i : ℕ) :
    ‖(Polynomial.C (1 : ℂ)).coeff i‖ ≤ 1 := by
  by_cases hi : i = 0
  · subst hi
    have e : (Polynomial.C (1 : ℂ)).coeff 0 = (1 : ℂ) := by simp
    rw [e]
    norm_num
  · rw [Polynomial.coeff_C, ite_eq_right hi]
    simp

private theorem regZero_coeff_norm_le_one (i : ℕ) :
    ‖(0 : Polynomial ℂ).coeff i‖ ≤ 1 := by
  simp

/-- Instance of `certified_phase_recovery_cost_and_error_bound` on the two-element phase list `[1/2, 1/2]`: both steps carry the
nondegenerate divisor certificate `1/2`, the certified operation count is `4 * 2 ^ 2 + 12 * 2`,
and the readout error is bounded by the explicit recurrence `certPhaseBound`. -/
private theorem certified_stripping_two_phases :
    regRun2.certOps = 4 * 2 ^ 2 + 12 * 2
      ∧ ∀ k < 2, ‖regRun2.certGammas.getD k 0 - [(1 / 2 : ℂ), 1 / 2].getD k 0‖
          ≤ certPhaseBound (1 / 2 : ℝ) (1 / 2 : ℝ) 1 0 k := by
  have keyA1 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 1).1
      = Polynomial.C regM := by
    rw [regIdeal1, ← certRefA_eq_step, regNLFT2_snd, regNLFT2_fst, regReadout2,
      regRot2A]
  have keyB1 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 1).2
      = Polynomial.C (regM * (1 / 2 : ℂ)) := by
    rw [regIdeal1', ← certRefB_eq_step, regNLFT2_snd, regNLFT2_fst, regReadout2,
      regRot2B]
  have eS1 : (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.1
      = Polynomial.C regM := regIdeal1.symm.trans keyA1
  have eS2 : (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2).2.2
      = Polynomial.C (regM * (1 / 2 : ℂ)) := regIdeal1'.symm.trans keyB1
  have hcoef1 : (Polynomial.C (regM * (1 / 2 : ℂ))).coeff 0 = regM * (1 / 2 : ℂ) := by
    simp
  have hcoefM : (Polynomial.C regM).coeff 0 = regM := by simp
  have keyA2 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 2).1
      = Polynomial.C (1 : ℂ) := by
    rw [regIdeal2, ← certRefA_eq_step, eS2, eS1, hcoef1, hcoefM,
      mul_div_cancel_left₀ _ regM_ne_zero, regRot1A]
  have keyB2 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 2).2
      = 0 := by
    rw [regIdeal2', ← certRefB_eq_step, eS2, eS1, hcoef1, hcoefM,
      mul_div_cancel_left₀ _ regM_ne_zero, regRot1B]
  have hγcI : ∀ k < 2,
      1 / 2 ≤ ‖(idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 k).1.coeff 0‖ := by
    intro k hk
    match k, hk with
    | 0, _ =>
      show 1 / 2 ≤ ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1.coeff 0‖
      rw [regNLFT2_fst]
      exact regDivOK2
    | 1, _ =>
      rw [keyA1]
      exact regDivOK1
  have hmag : ∀ k ≤ 2, ∀ i,
      ‖(regRun2.certPairAt k).1.coeff i‖ ≤ 1 ∧ ‖(regRun2.certPairAt k).2.coeff i‖ ≤ 1
        ∧ ‖(idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 k).1.coeff i‖ ≤ 1
        ∧ ‖(idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 k).2.coeff i‖ ≤ 1 := by
    intro k hk i
    match k, hk with
    | 0, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1.coeff i‖ ≤ 1
        rw [regNLFT2_fst]
        exact regA2_coeff_norm_le_one i
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2.coeff i‖ ≤ 1
        rw [regNLFT2_snd]
        exact regB2_coeff_norm_le_one i
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1.coeff i‖ ≤ 1
        rw [regNLFT2_fst]
        exact regA2_coeff_norm_le_one i
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2.coeff i‖ ≤ 1
        rw [regNLFT2_snd]
        exact regB2_coeff_norm_le_one i
    | 1, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖(Polynomial.C regM).coeff i‖ ≤ 1
        exact regCM_coeff_norm_le_one i
      · show ‖(Polynomial.C (regM * (1 / 2 : ℂ))).coeff i‖ ≤ 1
        exact regCMhalf_coeff_norm_le_one i
      · rw [keyA1]
        exact regCM_coeff_norm_le_one i
      · rw [keyB1]
        exact regCMhalf_coeff_norm_le_one i
    | 2, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖(certRefA ((1 / 2 : ℂ)) (Polynomial.C regM)
            (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i‖ ≤ 1
        rw [regRot1A]
        exact regC1_coeff_norm_le_one i
      · show ‖(certRefB ((1 / 2 : ℂ)) (Polynomial.C regM)
            (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i‖ ≤ 1
        rw [regRot1B]
        exact regZero_coeff_norm_le_one i
      · rw [keyA2]
        exact regC1_coeff_norm_le_one i
      · rw [keyB2]
        exact regZero_coeff_norm_le_one i
  exact certified_phase_recovery_cost_and_error_bound (1 / 2 : ℝ) (1 / 2 : ℝ) 1 0 (by norm_num)
    [(1 / 2 : ℂ), 1 / 2] 2 (by simp) (by norm_num)
    (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2 regRun2
    regSteps2 (fun i => ⟨by simp, by simp⟩) hγcI hmag

/-- The certified operation count on the two-element instance, numerically: `40`. -/
example : regRun2.certOps = 40 := by
  have h := certified_stripping_two_phases.1
  rw [h]
  norm_num

/-! ## The three-element phase list [1/2, 1/2, 1/2] -/

private theorem regM_mul_norm_le_one (c : ℂ) (hc : ‖c‖ ≤ 1) : ‖regM * c‖ ≤ 1 := by
  rw [Complex.norm_mul]
  calc ‖regM‖ * ‖c‖ ≤ 1 * ‖c‖ :=
        mul_le_mul_of_nonneg_right regM_norm_le_one (norm_nonneg c)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = 1 := by norm_num

private theorem regCX_coeff {a : ℂ} {k n : ℕ} :
    (Polynomial.C a * Polynomial.X ^ k).coeff n = if n = k then a else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> ring

private theorem regCX1_coeff {a : ℂ} {n : ℕ} :
    (Polynomial.C a * Polynomial.X).coeff n = if n = 1 then a else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
  by_cases h : n = 1
  · subst h
    norm_num
  · have h' : ¬(1 = n) := fun e => h e.symm
    rw [ite_eq_right h, ite_eq_right h']
    ring

/-- First component of the NLFT image of the three-element phase list `[1/2, 1/2, 1/2]`. -/
private noncomputable def regA3 : Polynomial ℂ :=
  Polynomial.C regM * (Polynomial.C ((4 / 5 : ℂ))
    - Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X
    - Polynomial.C ((1 / 5 : ℂ)) * Polynomial.X ^ 2)

/-- Second component of the NLFT image of the three-element phase list `[1/2, 1/2, 1/2]`. -/
private noncomputable def regB3 : Polynomial ℂ :=
  Polynomial.C regM * (Polynomial.C ((2 / 5 : ℂ))
    + Polynomial.C ((3 / 10 : ℂ)) * Polynomial.X
    + Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X ^ 2)

private theorem regA3_coeff (i : ℕ) :
    regA3.coeff i = if i = 0 then regM * ((4 / 5 : ℂ))
      else if i = 1 then -(regM * ((2 / 5 : ℂ)))
      else if i = 2 then -(regM * ((1 / 5 : ℂ))) else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp [regA3]
  · by_cases hi' : i = 1
    · subst hi'
      simp [regA3]
    · by_cases hi'' : i = 2
      · subst hi''
        simp [regA3]
      · rw [ite_eq_right hi, ite_eq_right hi', ite_eq_right hi'', regA3, Polynomial.coeff_C_mul,
          Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C,
          regCX1_coeff, regCX_coeff, ite_eq_right hi, ite_eq_right hi', ite_eq_right hi'']
        ring

private theorem regB3_coeff (i : ℕ) :
    regB3.coeff i = if i = 0 then regM * ((2 / 5 : ℂ))
      else if i = 1 then regM * ((3 / 10 : ℂ))
      else if i = 2 then regM * ((2 / 5 : ℂ)) else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp [regB3]
  · by_cases hi' : i = 1
    · subst hi'
      simp [regB3]
    · by_cases hi'' : i = 2
      · subst hi''
        simp [regB3]
      · rw [ite_eq_right hi, ite_eq_right hi', ite_eq_right hi'', regB3, Polynomial.coeff_C_mul,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
          regCX1_coeff, regCX_coeff, ite_eq_right hi, ite_eq_right hi', ite_eq_right hi'']
        ring

private theorem regXB2 : Polynomial.X * regB2
    = Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X
      + Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X ^ 2 := by
  rw [regB2, mul_add, Polynomial.X_mul_C, ← mul_assoc, Polynomial.X_mul_C, mul_assoc,
    ← pow_two]

/-- The NLFT image of the three-element list `[1/2, 1/2, 1/2]`: every coefficient is `regM`
times a rational. -/
private theorem regNLFT3_fst : (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 = regA3 := by
  have hpair : nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]
      = (layerC ((1 / 2 : ℂ)) • ((nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
            - (starRingEnd ℂ ((1 / 2 : ℂ)))
              • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2)),
          layerC ((1 / 2 : ℂ)) • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2
            + (1 / 2 : ℂ) • (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1)) := rfl
  rw [regNLFT2_fst, regNLFT2_snd, regLayerC_half, regConjHalf] at hpair
  rw [hpair, regXB2]
  dsimp only
  ext i
  by_cases hi : i = 0
  · subst hi
    norm_num [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub,
      Polynomial.coeff_add, regA2_coeff, regCX1_coeff, regCX_coeff, regA3_coeff]

  · by_cases hi' : i = 1
    · subst hi'
      norm_num [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub,
        Polynomial.coeff_add, regA2_coeff, regCX1_coeff, regCX_coeff, regA3_coeff]

    · by_cases hi'' : i = 2
      · subst hi''
        norm_num [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub,
          Polynomial.coeff_add, regA2_coeff, regCX1_coeff, regCX_coeff, regA3_coeff]

      · have hc1 : (Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X).coeff i = 0 := by
          rw [regCX1_coeff, ite_eq_right hi']
        have hc2 : (Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X ^ 2).coeff i = 0 := by
          rw [regCX_coeff, ite_eq_right hi'']
        have ha20 : regA2.coeff i = 0 := by
          rw [regA2_coeff, ite_eq_right hi, ite_eq_right hi']
        have ha30 : regA3.coeff i = 0 := by
          rw [regA3_coeff, ite_eq_right hi, ite_eq_right hi', ite_eq_right hi'']
        rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub, Polynomial.coeff_smul,
          smul_eq_mul, Polynomial.coeff_add, ha20, hc1, hc2, ha30]
        ring

private theorem regNLFT3_snd : (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 = regB3 := by
  have hpair : nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]
      = (layerC ((1 / 2 : ℂ)) • ((nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1
            - (starRingEnd ℂ ((1 / 2 : ℂ)))
              • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2)),
          layerC ((1 / 2 : ℂ)) • (Polynomial.X * (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).2
            + (1 / 2 : ℂ) • (nlftSU2 [(1 / 2 : ℂ), 1 / 2]).1)) := rfl
  rw [regNLFT2_fst, regNLFT2_snd, regLayerC_half, regConjHalf] at hpair
  rw [hpair, regXB2]
  dsimp only
  ext i
  by_cases hi : i = 0
  · subst hi
    norm_num [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add,
      regA2_coeff, regCX1_coeff, regCX_coeff, regB3_coeff]

  · by_cases hi' : i = 1
    · subst hi'
      norm_num [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add,
        regA2_coeff, regCX1_coeff, regCX_coeff, regB3_coeff]
      try ring
    · by_cases hi'' : i = 2
      · subst hi''
        norm_num [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add,
          regA2_coeff, regCX1_coeff, regCX_coeff, regB3_coeff]

      · have hc1 : (Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X).coeff i = 0 := by
          rw [regCX1_coeff, ite_eq_right hi']
        have hc2 : (Polynomial.C ((2 / 5 : ℂ)) * Polynomial.X ^ 2).coeff i = 0 := by
          rw [regCX_coeff, ite_eq_right hi'']
        have ha20 : regA2.coeff i = 0 := by
          rw [regA2_coeff, ite_eq_right hi, ite_eq_right hi']
        have hb30 : regB3.coeff i = 0 := by
          rw [regB3_coeff, ite_eq_right hi, ite_eq_right hi', ite_eq_right hi'']
        rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_smul, smul_eq_mul, hc1, hc2, ha20, hb30]
        ring

/-- Exact readout: for the three-element image, the second leading coefficient divided by the
first equals the true phase `1/2`. -/
private theorem regReadout3 : regB3.coeff 0 / regA3.coeff 0 = (1 / 2 : ℂ) := by
  have hA : regA3.coeff 0 = regM * ((4 / 5 : ℂ)) := by rw [regA3_coeff]; simp
  have hB : regB3.coeff 0 = regM * ((2 / 5 : ℂ)) := by rw [regB3_coeff]; simp
  have hne1 := regM_ne_zero
  have hne2 : regM * ((4 / 5 : ℂ)) ≠ 0 := mul_ne_zero regM_ne_zero (by norm_num)
  rw [hA, hB]
  field_simp
  norm_num

/-- One-step exact rotation identity: at readout `1/2`, the three-element image rotates back to
the image of `[1/2, 1/2]`. -/
private theorem regRot3A : certRefA ((1 / 2 : ℂ)) regA3 regB3 = regA2 := by
  ext i
  rw [certRefA_coeff, regLayerC_half, regConjHalf]
  by_cases hi : i = 0
  · subst hi
    have e1 : regA3.coeff 0 = regM * ((4 / 5 : ℂ)) := by rw [regA3_coeff]; norm_num
    have e2 : regB3.coeff 0 = regM * ((2 / 5 : ℂ)) := by rw [regB3_coeff]; norm_num
    have e3 : regA2.coeff 0 = (4 / 5 : ℂ) := by rw [regA2_coeff]; norm_num
    rw [e1, e2, e3]
    linear_combination regM_sq
  · by_cases hi' : i = 1
    · subst hi'
      have e1 : regA3.coeff 1 = -(regM * ((2 / 5 : ℂ))) := by rw [regA3_coeff]; norm_num
      have e2 : regB3.coeff 1 = regM * ((3 / 10 : ℂ)) := by rw [regB3_coeff]; norm_num
      have e3 : regA2.coeff 1 = -((1 / 5 : ℂ)) := by rw [regA2_coeff]; norm_num
      rw [e1, e2, e3]
      linear_combination (-(1 / 4 : ℂ)) * regM_sq
    · by_cases hi'' : i = 2
      · subst hi''
        have e1 : regA3.coeff 2 = -(regM * ((1 / 5 : ℂ))) := by rw [regA3_coeff]; norm_num
        have e2 : regB3.coeff 2 = regM * ((2 / 5 : ℂ)) := by rw [regB3_coeff]; norm_num
        have e3 : regA2.coeff 2 = 0 := by rw [regA2_coeff]; norm_num
        rw [e1, e2, e3]
        ring
      · have e1 : regA3.coeff i = 0 := by rw [regA3_coeff]; simp [hi, hi', hi'']
        have e2 : regB3.coeff i = 0 := by rw [regB3_coeff]; simp [hi, hi', hi'']
        have e3 : regA2.coeff i = 0 := by rw [regA2_coeff]; simp [hi, hi']
        rw [e1, e2, e3]
        ring

private theorem regRot3B : certRefB ((1 / 2 : ℂ)) regA3 regB3 = regB2 := by
  ext i
  rw [certRefB_coeff, regLayerC_half]
  by_cases hi : i = 0
  · subst hi
    have e1 : regB3.coeff 1 = regM * ((3 / 10 : ℂ)) := by rw [regB3_coeff]; norm_num
    have e2 : regA3.coeff 1 = -(regM * ((2 / 5 : ℂ))) := by rw [regA3_coeff]; norm_num
    have e3 : regB2.coeff 0 = (2 / 5 : ℂ) := by rw [regB2_coeff]; norm_num
    rw [e1, e2, e3]
    linear_combination ((1 / 2 : ℂ)) * regM_sq
  · by_cases hi' : i = 1
    · subst hi'
      have e1 : regB3.coeff 2 = regM * ((2 / 5 : ℂ)) := by rw [regB3_coeff]; norm_num
      have e2 : regA3.coeff 2 = -(regM * ((1 / 5 : ℂ))) := by rw [regA3_coeff]; norm_num
      have e3 : regB2.coeff 1 = (2 / 5 : ℂ) := by rw [regB2_coeff]; norm_num
      rw [e1, e2, e3]
      linear_combination ((1 / 2 : ℂ)) * regM_sq
    · by_cases hi'' : i = 2
      · subst hi''
        have e1 : regB3.coeff 3 = 0 := by rw [regB3_coeff]; norm_num
        have e2 : regA3.coeff 3 = 0 := by rw [regA3_coeff]; norm_num
        have e3 : regB2.coeff 2 = 0 := by rw [regB2_coeff]; norm_num
        rw [e1, e2, e3]
        ring
      · have h1 : ¬(i + 1 = 0) := by omega
        have h2 : ¬(i + 1 = 1) := by omega
        have h3 : ¬(i + 1 = 2) := by omega
        have e1 : regB3.coeff (i + 1) = 0 := by
          rw [regB3_coeff, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have e2 : regA3.coeff (i + 1) = 0 := by
          rw [regA3_coeff, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have e3 : regB2.coeff i = 0 := by rw [regB2_coeff]; simp [hi, hi']
        rw [e1, e2, e3]
        ring

private theorem regA3_coeff_norm_le_one (i : ℕ) : ‖regA3.coeff i‖ ≤ 1 := by
  rw [regA3_coeff]
  by_cases hi : i = 0
  · subst hi
    show ‖regM * ((4 / 5 : ℂ))‖ ≤ 1
    exact regM_mul_norm_le_one _ (by norm_num)
  · by_cases hi' : i = 1
    · subst hi'
      show ‖-(regM * ((2 / 5 : ℂ)))‖ ≤ 1
      rw [norm_neg]
      exact regM_mul_norm_le_one _ (by norm_num)
    · by_cases hi'' : i = 2
      · subst hi''
        show ‖-(regM * ((1 / 5 : ℂ)))‖ ≤ 1
        rw [norm_neg]
        exact regM_mul_norm_le_one _ (by norm_num)
      · simp [hi, hi', hi'']

private theorem regB3_coeff_norm_le_one (i : ℕ) : ‖regB3.coeff i‖ ≤ 1 := by
  rw [regB3_coeff]
  by_cases hi : i = 0
  · subst hi
    show ‖regM * ((2 / 5 : ℂ))‖ ≤ 1
    exact regM_mul_norm_le_one _ (by norm_num)
  · by_cases hi' : i = 1
    · subst hi'
      show ‖regM * ((3 / 10 : ℂ))‖ ≤ 1
      exact regM_mul_norm_le_one _ (by norm_num)
    · by_cases hi'' : i = 2
      · subst hi''
        show ‖regM * ((2 / 5 : ℂ))‖ ≤ 1
        exact regM_mul_norm_le_one _ (by norm_num)
      · simp [hi, hi', hi'']

/-- The first-step divisor certificate for the three-element image: `regC² = 4/5` gives
`regC ≥ 5/8`, hence `(4/5)·regC ≥ 1/2`. -/
private theorem regDivOK3 : 1 / 2 ≤ ‖regA3.coeff 0‖ := by
  rw [regA3_coeff]
  simp only [ite_true]
  rw [Complex.norm_mul]
  have h45 : ‖((4 / 5 : ℂ))‖ = 4 / 5 := by norm_num
  have h58 : (5 / 8 : ℝ) ≤ regC := by nlinarith [regC_sq, regC_pos]
  rw [h45, regM, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg regC_pos.le]
  nlinarith

/-! ## The three-step exactly certified run on the three-element list -/

private theorem regReadOK3 :
    ‖(1 / 2 : ℂ) - (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2.coeff 0
      / (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1.coeff 0‖ ≤ 1 / 2 := by
  rw [regNLFT3_snd, regNLFT3_fst, regReadout3]
  simp

private theorem regRot3AOK' : ∀ i,
    ‖regA2.coeff i - (certRefA ((1 / 2 : ℂ)) (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2).coeff i‖ ≤ 1 / 2 := by
  intro i
  rw [regNLFT3_fst, regNLFT3_snd]
  have h : ‖regA2.coeff i
      - (certRefA ((1 / 2 : ℂ)) regA3 regB3).coeff i‖ ≤ 1 / 2 := by
    rw [regRot3A]
    simp
  exact h

private theorem regRot3BOK' : ∀ i,
    ‖regB2.coeff i - (certRefB ((1 / 2 : ℂ)) (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2).coeff i‖ ≤ 1 / 2 := by
  intro i
  rw [regNLFT3_fst, regNLFT3_snd]
  have h : ‖regB2.coeff i
      - (certRefB ((1 / 2 : ℂ)) regA3 regB3).coeff i‖ ≤ 1 / 2 := by
    rw [regRot3B]
    simp
  exact h

private theorem regReadOK2 : ‖(1 / 2 : ℂ) - regB2.coeff 0 / regA2.coeff 0‖ ≤ 1 / 2 := by
  rw [regReadout2]
  simp

private theorem regDivOK3' : 1 / 2 ≤ ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1.coeff 0‖ := by
  rw [regNLFT3_fst]
  exact regDivOK3

/-- A three-step exactly certified run on the three-element phase list (all divisor
certificates are nondegenerate at `1/2`). -/
private noncomputable def regRun3 : CertLayerStrip (1 / 2 : ℝ) (1 / 2 : ℝ)
    (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 :=
  CertLayerStrip.more _ _
    ⟨(1 / 2 : ℂ), regA2, regB2, regReadOK3, regRot3AOK', regRot3BOK'⟩
    regDivOK3'
    (CertLayerStrip.more _ _
      ⟨(1 / 2 : ℂ), Polynomial.C regM, Polynomial.C (regM * (1 / 2 : ℂ)),
        regReadOK2, regRot2AOK, regRot2BOK⟩
      regDivOK2
      (CertLayerStrip.more _ _
        ⟨(1 / 2 : ℂ),
          certRefA ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ))),
          certRefB ((1 / 2 : ℂ)) (Polynomial.C regM) (Polynomial.C (regM * (1 / 2 : ℂ))),
          regReadOK1, regRot1AOK, regRot1BOK⟩
        regDivOK1
        (CertLayerStrip.stop _ _)))

private theorem regSteps3 : regRun3.certSteps = 3 := rfl

/-! ## Applying `certified_phase_recovery_cost_and_error_bound` to the three-element list -/

private theorem regIdeal3_1 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 1).1
      = (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2).2.1 := rfl

private theorem regIdeal3_1' :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 1).2
      = (layerStripStepSU2 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
          (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2).2.2 := rfl

private theorem regKey3A1 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 1).1
      = regA2 := by
  rw [regIdeal3_1, ← certRefA_eq_step, regNLFT3_snd, regNLFT3_fst, regReadout3, regRot3A]

private theorem regKey3B1 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 1).2
      = regB2 := by
  rw [regIdeal3_1', ← certRefB_eq_step, regNLFT3_snd, regNLFT3_fst, regReadout3, regRot3B]

private theorem regKey3A2 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 2).1
      = Polynomial.C regM := by
  have hp1 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 1) = (regA2, regB2) := by
    rw [Prod.ext_iff]
    exact ⟨regKey3A1, regKey3B1⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, idealPair_succ, hp1]
  dsimp only [stepPair]
  rw [← certRefA_eq_step, regReadout2, regRot2A]

private theorem regKey3B2 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 2).2
      = Polynomial.C (regM * (1 / 2 : ℂ)) := by
  have hp1 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 1) = (regA2, regB2) := by
    rw [Prod.ext_iff]
    exact ⟨regKey3A1, regKey3B1⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, idealPair_succ, hp1]
  dsimp only [stepPair]
  rw [← certRefB_eq_step, regReadout2, regRot2B]

private theorem regKey3A3 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 3).1
      = Polynomial.C (1 : ℂ) := by
  have hp2 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 2)
      = (Polynomial.C regM, Polynomial.C (regM * (1 / 2 : ℂ))) := by
    rw [Prod.ext_iff]
    exact ⟨regKey3A2, regKey3B2⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, idealPair_succ, hp2]
  dsimp only [stepPair]
  rw [← certRefA_eq_step]
  have hcoef1 : (Polynomial.C (regM * (1 / 2 : ℂ))).coeff 0 = regM * (1 / 2 : ℂ) := by simp
  have hcoefM : (Polynomial.C regM).coeff 0 = regM := by simp
  rw [hcoef1, hcoefM, mul_div_cancel_left₀ _ regM_ne_zero, regRot1A]

private theorem regKey3B3 :
    (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 3).2
      = 0 := by
  have hp2 : (idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 2)
      = (Polynomial.C regM, Polynomial.C (regM * (1 / 2 : ℂ))) := by
    rw [Prod.ext_iff]
    exact ⟨regKey3A2, regKey3B2⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, idealPair_succ, hp2]
  dsimp only [stepPair]
  rw [← certRefB_eq_step]
  have hcoef1 : (Polynomial.C (regM * (1 / 2 : ℂ))).coeff 0 = regM * (1 / 2 : ℂ) := by simp
  have hcoefM : (Polynomial.C regM).coeff 0 = regM := by simp
  rw [hcoef1, hcoefM, mul_div_cancel_left₀ _ regM_ne_zero, regRot1B]

/-- Instance of `certified_phase_recovery_cost_and_error_bound` on the three-element phase list `[1/2, 1/2, 1/2]`: all three steps
carry the nondegenerate divisor certificate `1/2`, the certified operation count is
`4 * 3 ^ 2 + 12 * 3`, and the readout error is bounded by the explicit recurrence
`certPhaseBound`. -/
private theorem certified_stripping_three_phases :
    regRun3.certOps = 4 * 3 ^ 2 + 12 * 3
      ∧ ∀ k < 3, ‖regRun3.certGammas.getD k 0 - [(1 / 2 : ℂ), 1 / 2, 1 / 2].getD k 0‖
          ≤ certPhaseBound (1 / 2 : ℝ) (1 / 2 : ℝ) 1 0 k := by
  have hγcI : ∀ k < 3,
      1 / 2 ≤ ‖(idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
        (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 k).1.coeff 0‖ := by
    intro k hk
    match k, hk with
    | 0, _ =>
      show 1 / 2 ≤ ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1.coeff 0‖
      exact regDivOK3'
    | 1, _ => rw [regKey3A1]; exact regDivOK2
    | 2, _ => rw [regKey3A2]; exact regDivOK1
  have hmag : ∀ k ≤ 3, ∀ i,
      ‖(regRun3.certPairAt k).1.coeff i‖ ≤ 1 ∧ ‖(regRun3.certPairAt k).2.coeff i‖ ≤ 1
        ∧ ‖(idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
            (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 k).1.coeff i‖ ≤ 1
        ∧ ‖(idealPair (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1
            (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 k).2.coeff i‖ ≤ 1 := by
    intro k hk i
    match k, hk with
    | 0, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1.coeff i‖ ≤ 1
        rw [regNLFT3_fst]
        exact regA3_coeff_norm_le_one i
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2.coeff i‖ ≤ 1
        rw [regNLFT3_snd]
        exact regB3_coeff_norm_le_one i
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1.coeff i‖ ≤ 1
        rw [regNLFT3_fst]
        exact regA3_coeff_norm_le_one i
      · show ‖(nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2.coeff i‖ ≤ 1
        rw [regNLFT3_snd]
        exact regB3_coeff_norm_le_one i
    | 1, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖regA2.coeff i‖ ≤ 1
        exact regA2_coeff_norm_le_one i
      · show ‖regB2.coeff i‖ ≤ 1
        exact regB2_coeff_norm_le_one i
      · rw [regKey3A1]
        exact regA2_coeff_norm_le_one i
      · rw [regKey3B1]
        exact regB2_coeff_norm_le_one i
    | 2, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖(Polynomial.C regM).coeff i‖ ≤ 1
        exact regCM_coeff_norm_le_one i
      · show ‖(Polynomial.C (regM * (1 / 2 : ℂ))).coeff i‖ ≤ 1
        exact regCMhalf_coeff_norm_le_one i
      · rw [regKey3A2]
        exact regCM_coeff_norm_le_one i
      · rw [regKey3B2]
        exact regCMhalf_coeff_norm_le_one i
    | 3, _ =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ‖(certRefA ((1 / 2 : ℂ)) (Polynomial.C regM)
            (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i‖ ≤ 1
        rw [regRot1A]
        exact regC1_coeff_norm_le_one i
      · show ‖(certRefB ((1 / 2 : ℂ)) (Polynomial.C regM)
            (Polynomial.C (regM * (1 / 2 : ℂ)))).coeff i‖ ≤ 1
        rw [regRot1B]
        exact regZero_coeff_norm_le_one i
      · rw [regKey3A3]
        exact regC1_coeff_norm_le_one i
      · rw [regKey3B3]
        exact regZero_coeff_norm_le_one i
  exact certified_phase_recovery_cost_and_error_bound (1 / 2 : ℝ) (1 / 2 : ℝ) 1 0 (by norm_num)
    [(1 / 2 : ℂ), 1 / 2, 1 / 2] 3 (by simp) (by norm_num)
    (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).1 (nlftSU2 [(1 / 2 : ℂ), 1 / 2, 1 / 2]).2 regRun3
    regSteps3 (fun i => ⟨by simp, by simp⟩) hγcI hmag

/-- The certified operation count on the three-element instance, numerically: `72`. -/
example : regRun3.certOps = 72 := by
  have h := certified_stripping_three_phases.1
  rw [h]
  norm_num

#print axioms certified_stripping_three_phases

#print axioms certified_stripping_two_phases

#print axioms certified_stripping_one_phase

end QatlibTests.CertifiedPhaseStrippingRegression
