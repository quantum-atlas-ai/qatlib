/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QLinSysDense17.MainResults.QsveCore
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.ScaleEightCoherentAmplification

@[expose] public section

/-!
# Signed reciprocal readout for dense linear systems

Algorithm 2 of arXiv:1704.06174v2 rotates a success ancilla using a reciprocal
eigenvalue estimate. For supplied signed spectral labels on the promised
well-conditioned interval we construct this unitary, prove its success mass,
and quantify the error of the normalized postselected vector.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open scoped BigOperators

noncomputable section

namespace Qatlib.Papers.QLinSysDense17.MainResults.SignedReciprocal

variable {J I : Type} [Fintype J] [Fintype I]

/-- Recover the signed estimate by comparing unshifted and shifted singular estimates. -/
def signedEstimate (a shifted : ℝ) : ℝ := if shifted < a then -a else a

/-- At shift `κ⁻¹` the exact magnitude comparison has a gap of `κ⁻¹` on either signed
spectral interval. Estimation errors strictly below half that gap preserve the sign. -/
theorem signed_estimate_error (κ δ l a shifted : ℝ) (hκ : 0 < κ)
    (hgap : κ⁻¹ ≤ |l|) (hδ : 2 * δ < κ⁻¹)
    (ha : |a - (|l|)| ≤ δ) (hs : |shifted - (|l + κ⁻¹|)| ≤ δ) :
    |signedEstimate a shifted - l| ≤ δ := by
  have hp : 0 < κ⁻¹ := inv_pos.mpr hκ
  by_cases hn : l < 0
  · have hneg : l + κ⁻¹ ≤ 0 := by
      rw [abs_of_neg hn] at hgap
      linarith
    rw [abs_of_neg hn] at ha
    rw [abs_of_nonpos hneg] at hs
    have hlt : shifted < a := by linarith [(abs_le.mp ha).1, (abs_le.mp hs).2]
    rw [signedEstimate, ite_eq_left hlt, show -a - l = -(a - -l) by ring, abs_neg]
    exact ha
  · have hnon : 0 ≤ l := le_of_not_gt hn
    rw [abs_of_nonneg hnon] at ha
    rw [abs_of_nonneg (add_nonneg hnon hp.le)] at hs
    have hge : ¬ shifted < a := by linarith [(abs_le.mp ha).2, (abs_le.mp hs).1]
    rwa [signedEstimate, ite_eq_right hge]

/-- Eigenbasis amplitudes of the accepted branch. -/
def accepted (κ : ℝ) (spectrum : J → ℝ) (b : QState J) : QState J :=
  fun j => ((κ⁻¹ / spectrum j : ℝ) : ℂ) * b j

section ControlledRotation

variable [DecidableEq J]

/-- The label-controlled reciprocal rotation of the single success bit. -/
def reciprocalGate (κ : ℝ) (spectrum : J → ℝ) : Matrix (J × Bool) (J × Bool) ℂ :=
  select fun j => scaleEightRotation (κ⁻¹ / spectrum j)

/-- The controlled rotation is unitary throughout the allowed signed inversion interval. -/
theorem reciprocal_gate_unitary (κ : ℝ) (spectrum : J → ℝ) (hκ : 1 ≤ κ)
    (hl : ∀ j, κ⁻¹ ≤ |spectrum j|) : reciprocalGate κ spectrum ∈ Matrix.unitaryGroup (J × Bool) ℂ := by
  have hκpos : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
  apply select_unitary
  intro j
  apply scaleEightRotation_unitary
  rw [abs_div, abs_of_pos hκpos, div_le_one (hκpos.trans_le (hl j))]
  exact hl j

/-- Starting the ancilla in zero gives the signed reciprocal in the zero output slice. -/
theorem zero_branch (κ : ℝ) (spectrum : J → ℝ) (b : QState J) :
    (fun j => ApplyGate (reciprocalGate κ spectrum) (TensorState b (Ket false)) (j, false)) =
      accepted κ spectrum b := by
  funext j
  simp [ApplyGate, reciprocalGate, select, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    TensorState, Ket, accepted, scaleEightRotation]

end ControlledRotation

/-- For an exact eigenbasis the accepted output is a scaled solution of the linear system. -/
theorem accepted_solves (A : Matrix I I ℂ) (v : J → QState I) (κ : ℝ)
    (spectrum : J → ℝ) (b : QState J) (hl : ∀ j, spectrum j ≠ 0)
    (he : ∀ j, A *ᵥ v j = (spectrum j : ℂ) • v j) :
    A *ᵥ (∑ j, accepted κ spectrum b j • v j) = ((κ⁻¹ : ℝ) : ℂ) • (∑ j, b j • v j) := by
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_smul, he, smul_smul, smul_smul]
  congr 1
  have hz : (spectrum j : ℂ) ≠ 0 := by exact_mod_cast hl j
  simp only [accepted, Complex.ofReal_div]
  field_simp

/-- Squared norm of the accepted slice, the physical success mass. -/
theorem success_mass_ge (κ : ℝ) (spectrum : J → ℝ) (b : QState J) (hκ : 1 ≤ κ)
    (hspectrum : ∀ j, κ⁻¹ ≤ |spectrum j| ∧ |spectrum j| ≤ 1) (hb : Normalized b) :
    (κ⁻¹) ^ 2 ≤ ‖toEuclidean_fromVec (accepted κ spectrum b)‖ ^ 2 := by
  have hκpos : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
  rw [norm_toEuclidean_fromVec_sq]
  change (∑ j, ‖b j‖ ^ 2) = 1 at hb
  calc
    _ = ∑ j, (κ⁻¹) ^ 2 * ‖b j‖ ^ 2 := by rw [← Finset.mul_sum, hb, mul_one]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simp only [accepted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hκpos, mul_pow]
      have hdiv : κ⁻¹ ≤ κ⁻¹ / |spectrum j| :=
        (le_div_iff₀ (hκpos.trans_le (hspectrum j).1)).2
          (mul_le_of_le_one_right hκpos.le (hspectrum j).2)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκpos.le hdiv 2) (sq_nonneg _)

private theorem reciprocal_relative (κ δ x y : ℝ) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hx : κ⁻¹ ≤ |x|) (hy : κ⁻¹ ≤ |y|) (h : |y - x| ≤ δ) :
    |κ⁻¹ / y - κ⁻¹ / x| ≤ κ * δ * |κ⁻¹ / x| := by
  have hγ : 0 < κ⁻¹ := inv_pos.mpr hκ
  have hxn := abs_pos.mp (hγ.trans_le hx)
  have hyn := abs_pos.mp (hγ.trans_le hy)
  have hh : |x - y| / |y| ≤ κ * δ := by
    apply (div_le_iff₀ (hγ.trans_le hy)).2
    calc
      _ = |y - x| := abs_sub_comm _ _
      _ ≤ δ := h
      _ = κ * δ * κ⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (mul_nonneg hκ.le hδ)
  calc
    _ = |(κ⁻¹ / x) * ((x - y) / y)| := by
      congr 1
      field_simp
    _ = |κ⁻¹ / x| * (|x - y| / |y|) := by simp only [abs_mul, abs_div]
    _ ≤ _ := by
      rw [mul_comm (κ * δ)]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

/-- The conditional accepted vector in the Euclidean eigenbasis. -/
def normalizedAccepted (κ : ℝ) (spectrum : J → ℝ) (b : QState J) : EuclideanSpace ℂ J :=
  ‖toEuclidean_fromVec (accepted κ spectrum b)‖⁻¹ • toEuclidean_fromVec (accepted κ spectrum b)

private theorem normalize_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have hs : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
    rw [smul_sub, sub_smul]
    abel
  have hscalar : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ = |‖u‖ - ‖v‖| / ‖v‖ := by
    rw [show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by field_simp,
      abs_div, abs_sub_comm ‖v‖, abs_of_pos (mul_pos hu hv)]
    field_simp
  rw [hs]
  calc
    _ ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ := norm_add_le _ _
    _ = ‖v‖⁻¹ * ‖u - v‖ + |‖u‖ - ‖v‖| / ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv), hscalar]
    _ ≤ ‖v‖⁻¹ * ‖u - v‖ + ‖u - v‖ / ‖v‖ :=
      add_le_add_right (div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) hv.le) _
    _ = _ := by ring

/-- A uniform signed spectral estimation error `δ` gives a normalized solution error of at
most `2 * κ * δ`. Both input label families stay within the promised invertible range. -/
theorem normalized_solution_error (κ δ : ℝ) (spectrum approx : J → ℝ) (b : QState J)
    (hκ : 1 ≤ κ) (hδ : 0 ≤ δ) (hb : Normalized b)
    (hspectrum : ∀ j, κ⁻¹ ≤ |spectrum j| ∧ |spectrum j| ≤ 1)
    (ha : ∀ j, κ⁻¹ ≤ |approx j| ∧ |approx j| ≤ 1)
    (he : ∀ j, |approx j - spectrum j| ≤ δ) :
    ‖normalizedAccepted κ approx b - normalizedAccepted κ spectrum b‖ ≤ 2 * κ * δ := by
  let u := toEuclidean_fromVec (accepted κ approx b)
  let v := toEuclidean_fromVec (accepted κ spectrum b)
  have hκp : 0 < κ := by linarith
  have hu' : (κ⁻¹) ^ 2 ≤ ‖u‖ ^ 2 := success_mass_ge κ approx b hκ ha hb
  have hv' : (κ⁻¹) ^ 2 ≤ ‖v‖ ^ 2 := success_mass_ge κ spectrum b hκ hspectrum hb
  have hu : 0 < ‖u‖ := by
    have hp : 0 < (κ⁻¹) ^ 2 := by positivity
    nlinarith [norm_nonneg u]
  have hv : 0 < ‖v‖ := by
    have hp : 0 < (κ⁻¹) ^ 2 := by positivity
    nlinarith [norm_nonneg v]
  have hrel : ‖u - v‖ ≤ κ * δ * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq (x := v), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [u, v, PiLp.sub_apply, toEuclidean_fromVec_apply, accepted]
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hp := pow_le_pow_left₀ (abs_nonneg _)
      (reciprocal_relative κ δ (spectrum j) (approx j) hκp hδ (hspectrum j).1 (ha j).1 (he j)) 2
    simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_right hp (sq_nonneg ‖b j‖)
  change ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ _
  apply (normalize_difference u v hu hv).trans
  apply (div_le_iff₀ hv).2
  nlinarith [mul_le_mul_of_nonneg_left hrel (by norm_num : (0 : ℝ) ≤ 2)]

end Qatlib.Papers.QLinSysDense17.MainResults.SignedReciprocal
