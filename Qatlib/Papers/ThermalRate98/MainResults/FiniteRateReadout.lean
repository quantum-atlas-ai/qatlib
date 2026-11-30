/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ThermalRate98.MainResults.RateIntegral
public import Qatlib.Papers.ThermalRate98.MainResults.ThermalCutoff

@[expose] public section

/-!
# Finite-window thermal rate readout

For [LidarWang1999], Eqs. (9) and (16) and the paragraph following Eq. (16),
the truncated spectral readout integrates the retained terms in closed form. A zero energy
gap contributes zero, including for distinct indices in a degenerate eigenspace. The error
bound includes the window length, the inverse reactant factor and the inverse-square `ħ`
prefactor of the physical correlation. The retained pair count measures the spectral sum
given the energies and overlaps. Spectral data acquisition and the scattering limit are outside
this finite-window model.

[Fixed source, pp. 3–4](https://arxiv.org/pdf/quant-ph/9807009v1#page=3).
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.ThermalRate98.MainResults

open Matrix Qatlib.Papers.ThermalRate98.MainResults

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The levels below the energy cutoff, including each retained index of a degenerate level. -/
def retainedLevels (E : I → ℝ) (cutoff : ℝ) : Finset I :=
  Finset.univ \ energyTail E cutoff

omit [Fintype I] [DecidableEq I] in
/-- The integrated Eq. (16) summand for a supplied overlap, with zero for a vanishing gap. -/
def integratedFluxEntry (β ħ T en em : ℝ) (overlap : ℂ) : ℂ :=
  if em - en = 0 then 0 else
    Complex.exp (-(β * (en + em)) / 2) *
      ((((en - em : ℝ) : ℂ) ^ 2) * (Complex.normSq overlap : ℂ)) *
      ((Complex.exp (Complex.I * (((em - en) / ħ : ℝ) : ℂ) * T) - 1) /
        (Complex.I * (((em - en) / ħ : ℝ) : ℂ)))

omit [Fintype I] [DecidableEq I] in
/-- The closed-form entry integrates the oscillatory term even for repeated energies. -/
theorem integrated_flux_entry_eq_integral (β ħ T : ℝ) (E : I → ℝ) (S : I → I → ℂ)
    (hħ : ħ ≠ 0) (n m : I) :
    integratedFluxEntry β ħ T (E n) (E m) (S n m) =
      ∫ t in (0 : ℝ)..T, eq16Summand β t ħ E S n m := by
  by_cases hgap : E m - E n = 0
  · have heq := sub_eq_zero.mp hgap
    simp [integratedFluxEntry, eq16Summand, heq]
  · simp only [integratedFluxEntry, hgap, ite_false]
    have h := integral_eq16_term β ħ (E n) (E m)
      ((((E n - E m : ℝ) : ℂ) ^ 2) * (Complex.normSq (S n m) : ℂ)) T hgap hħ
    rw [← h]
    simp only [eq16Summand, mul_assoc]

/-- A list of the ordered spectral pairs evaluated in the finite-window readout. -/
def retainedPairSchedule (E : I → ℝ) (cutoff : ℝ) : List (I × I) :=
  ((retainedLevels E cutoff) ×ˢ (retainedLevels E cutoff)).toList

/-- The truncated readout sums the integrated entries over the retained pair schedule. Its
prefactor includes the inverse reactant partition factor and `ħ⁻²`. -/
def finiteRateReadout (Qr : ℂ) (β ħ T cutoff : ℝ) (E : I → ℝ) (S : I → I → ℂ) : ℂ :=
  (Qr⁻¹ * ((ħ⁻¹)^2 : ℂ)) *
    ((retainedPairSchedule E cutoff).map
      (fun p => integratedFluxEntry β ħ T (E p.1) (E p.2) (S p.1 p.2))).sum

private theorem retained_pairs_eq_sdiff (E : I → ℝ) (cutoff : ℝ) :
    (retainedLevels E cutoff) ×ˢ (retainedLevels E cutoff) =
      Finset.univ \ tailPairs E cutoff := by
  classical
  ext p
  simp [retainedLevels, energyTail, tailPairs, not_or]

omit [Fintype I] [DecidableEq I] in
private theorem continuous_summand (β ħ : ℝ) (E : I → ℝ) (S : I → I → ℂ) (p : I × I) :
    Continuous (fun t => eq16Summand β t ħ E S p.1 p.2) := by
  unfold eq16Summand
  fun_prop

/-- Given a spectral frame and overlap data, the readout uses the square of the number of
retained levels in spectral entry evaluations. Its error against the normalized physical
finite-window flux integral is bounded by the integrated weighted tail. -/
theorem finite_rate_readout_guarantee (Qr : ℂ) (β ħ T cutoff gap ov : ℝ)
    (H V : Matrix I I ℂ) (E : I → ℝ) (surface : I → ℂ)
    (hβ : 0 < β) (hħ : ħ ≠ 0) (hE0 : ∀ k, 0 ≤ E k)
    (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hH : H = V * Matrix.diagonal (fun n => (E n : ℂ)) * Vᴴ)
    (hsurface : ∀ k, (surface k).im = 0)
    (hgap : ∀ n m, |E n - E m| ≤ gap)
    (hov : ∀ n m, ‖∑ k, star (V k n) * V k m * surface k‖ ≤ ov) :
    let S := fun n m => ∑ k, star (V k n) * V k m * surface k
    (retainedPairSchedule E cutoff).length = (retainedLevels E cutoff).card ^ 2 ∧
    ‖Qr⁻¹ * (∫ t in (0 : ℝ)..T, physicalFluxCorrelation β t ħ H (Matrix.diagonal surface)) -
        finiteRateReadout Qr β ħ T cutoff E S‖ ≤
      ‖Qr⁻¹ * ((ħ⁻¹)^2 : ℂ)‖ * |T| *
        ((Fintype.card I : ℝ) ^ 2 * Real.exp (-(β * cutoff) / 2) * gap ^ 2 * ov ^ 2) := by
  dsimp only
  constructor
  · simp [retainedPairSchedule, pow_two]
  let S := fun n m => ∑ k, star (V k n) * V k m * surface k
  let f := fun (p : I × I) (t : ℝ) => eq16Summand β t ħ E S p.1 p.2
  let A := Qr⁻¹ * ((ħ⁻¹)^2 : ℂ)
  let tail := tailPairs E cutoff
  let g := fun p => ∫ t in (0 : ℝ)..T, f p t
  have hphysical (t : ℝ) : physicalFluxCorrelation β t ħ H (Matrix.diagonal surface) =
      ((ħ⁻¹)^2 : ℂ) * ∑ p, f p t := by
    rw [physical_flux_correlation_eq16 β t ħ H V E surface hsurface hV hH]
    congr 1
    rw [← Finset.univ_product_univ, Finset.sum_product]
    rfl
  have hfull : Qr⁻¹ * (∫ t in (0 : ℝ)..T,
      physicalFluxCorrelation β t ħ H (Matrix.diagonal surface)) = A * ∑ p, g p := by
    simp_rw [hphysical]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum, ← mul_assoc]
    intro p _
    exact (continuous_summand β ħ E S p).intervalIntegrable _ _
  have hread : finiteRateReadout Qr β ħ T cutoff E S = A * ∑ p ∈ Finset.univ \ tail, g p := by
    unfold finiteRateReadout retainedPairSchedule
    simp_rw [integrated_flux_entry_eq_integral β ħ T E S hħ]
    rw [retained_pairs_eq_sdiff]
    simp [A, g, f, tail]
  change ‖_ - finiteRateReadout Qr β ħ T cutoff E S‖ ≤ ‖A‖ * |T| * _
  rw [hfull, hread, ← mul_sub]
  have hsplit : (∑ p ∈ Finset.univ \ tail, g p) + ∑ p ∈ tail, g p = ∑ p, g p :=
    Finset.sum_sdiff (Finset.subset_univ tail)
  rw [← hsplit, add_sub_cancel_left, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  calc
    ‖∑ p ∈ tail, g p‖ ≤ ∑ p ∈ tail, ‖g p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ tail, |T| * ‖f p 0‖ := by
      apply Finset.sum_le_sum
      intro p _
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := f p) (C := ‖f p 0‖) (fun t _ => by
          dsimp [f]
          rw [eq16Summand_norm, eq16Summand_norm])
      simpa [g, sub_zero, mul_comm] using h
    _ = |T| * ∑ p ∈ tail, ‖f p 0‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weighted_tail_bound β 0 ħ cutoff gap ov hβ E hE0 S hgap hov) (abs_nonneg T)

end Qatlib.Papers.ThermalRate98.MainResults
