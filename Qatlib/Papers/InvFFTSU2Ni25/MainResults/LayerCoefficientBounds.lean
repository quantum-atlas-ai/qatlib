/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.InvFFTSU2Ni25.MainResults.SourceModel.SourceModel
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Coefficient invariants for inverse nonlinear Fourier layer stripping

[NiSarkarYingLin2025], Lemma 4.1 ([arXiv v1, §4.1](https://arxiv.org/html/2505.12615v1#S4.SS1)).
The constant coefficient grows by the normalizing factor of each SU(2)
rotation. The full finite squared coefficient mass is preserved by rotation
and by shifting the second column, whose discarded constant coefficient
vanishes. The finite reflected-parameter bound follows for unit input mass.
-/

namespace Qatlib.Papers.InvFFTSU2Ni25.MainResults

open scoped BigOperators
open Polynomial
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Papers.InvFFTSU2Ni25.MainResults

/-- The positive denominator for the rotation produced by one reflection coefficient. -/
noncomputable def stripScale (g : ℂ) : ℝ := Real.sqrt (1 + Complex.normSq g)

/-- Each rotation denominator is strictly positive. -/
private theorem strip_scale_pos (g : ℂ) : 0 < stripScale g :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg g))

/-- Lemma 4.1(a) for one exact polynomial step. -/
private theorem step_constant_coefficient (A B : Polynomial ℂ) (hA : A.coeff 0 ≠ 0) :
    (layerStripStepSU2 A B).2.1.coeff 0 =
      A.coeff 0 * (stripScale (B.coeff 0 / A.coeff 0) : ℂ) := by
  let g := B.coeff 0 / A.coeff 0
  let s := stripScale g
  have hb : g * A.coeff 0 = B.coeff 0 := div_mul_cancel₀ _ hA
  have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (strip_scale_pos g).ne'
  have hs : ((s : ℝ) : ℂ) ^ 2 = 1 + (Complex.normSq g : ℂ) := by
    exact_mod_cast Real.sq_sqrt (add_nonneg zero_le_one (Complex.normSq_nonneg g))
  change (((s⁻¹ : ℝ) : ℂ) • (A + (starRingEnd ℂ g) • B)).coeff 0 = _
  rw [coeff_smul, coeff_add, coeff_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_inv]
  change (s : ℂ)⁻¹ * (A.coeff 0 + (starRingEnd ℂ g) * B.coeff 0) = A.coeff 0 * (s : ℂ)
  rw [← hb, ← mul_assoc (starRingEnd ℂ g), mul_comm (starRingEnd ℂ g) g, Complex.mul_conj]
  have hsum : A.coeff 0 + (Complex.normSq g : ℂ) * A.coeff 0 = A.coeff 0 * (s : ℂ) ^ 2 := by
    rw [hs]
    ring
  rw [hsum]
  field_simp

/-- The constant coefficient at every stage is the input constant times the product of the
rotation denominators. -/
theorem strip_constant_coefficient_product (A B : Polynomial ℂ) (hA : A.coeff 0 ≠ 0) (k : ℕ) :
    a0k A B k = A.coeff 0 * ((∏ i ∈ Finset.range k, stripScale (stripGamma A B i) : ℝ) : ℂ) := by
  induction k with
  | zero => simp [a0k, stripPair]
  | succ k ih =>
    have hp : 0 < ∏ i ∈ Finset.range k, stripScale (stripGamma A B i) :=
      Finset.prod_pos fun i _ => strip_scale_pos (stripGamma A B i)
    have hpn : ((∏ i ∈ Finset.range k, stripScale (stripGamma A B i) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hp.ne'
    have hk : a0k A B k ≠ 0 := by rw [ih]; exact mul_ne_zero hA hpn
    have hstep : a0k A B (k + 1) = a0k A B k * (stripScale (stripGamma A B k) : ℂ) :=
      step_constant_coefficient (stripPair A B k).1 (stripPair A B k).2 hk
    rw [hstep, ih, Finset.prod_range_succ, Complex.ofReal_mul, mul_assoc]

/-- The squared coefficient mass in the first n rows of a polynomial pair. -/
noncomputable def coefficientMass (n : ℕ) (A B : Polynomial ℂ) : ℝ :=
  ∑ j ∈ Finset.range n, (Complex.normSq (A.coeff j) + Complex.normSq (B.coeff j))

/-- A normalized layer rotation preserves the squared mass of a two-entry row. -/
private theorem row_mass_rotation (a b g : ℂ) :
    let c : ℂ := ((stripScale g)⁻¹ : ℝ)
    Complex.normSq (c * (a + (starRingEnd ℂ g) * b)) +
      Complex.normSq (c * (b - g * a)) = Complex.normSq a + Complex.normSq b := by
  intro c
  have hrow : Complex.normSq (a + (starRingEnd ℂ g) * b) + Complex.normSq (b - g * a) =
      (1 + Complex.normSq g) * (Complex.normSq a + Complex.normSq b) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hpos : (0 : ℝ) < 1 + Complex.normSq g :=
    add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg g)
  have hc : Complex.normSq c * (1 + Complex.normSq g) = 1 := by
    change Complex.normSq (((stripScale g)⁻¹ : ℝ) : ℂ) * _ = _
    rw [Complex.normSq_ofReal, ← sq, inv_pow, stripScale, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  rw [Complex.normSq_mul, Complex.normSq_mul, ← mul_add, hrow, ← mul_assoc, hc, one_mul]

/-- A layer preserves finite coefficient mass when the coefficients are zero above the window. -/
theorem layer_step_preserves_coefficient_mass (n : ℕ) (A B : Polynomial ℂ)
    (hA : A.coeff 0 ≠ 0) (ha : A.coeff n = 0) (hb : B.coeff n = 0) :
    coefficientMass n (layerStripStepSU2 A B).2.1 (layerStripStepSU2 A B).2.2 =
      coefficientMass n A B := by
  let g := B.coeff 0 / A.coeff 0
  let c : ℂ := ((stripScale g)⁻¹ : ℝ)
  let second : ℕ → ℝ := fun j => Complex.normSq (c * (B.coeff j - g * A.coeff j))
  have hshift : (∑ j ∈ Finset.range n, second (j + 1)) = ∑ j ∈ Finset.range n, second j := by
    have h0 : second 0 = 0 := by
      simp [second, g, div_mul_cancel₀ _ hA]
    have hn : second n = 0 := by simp [second, ha, hb]
    have h1 := Finset.sum_range_succ' second n
    have h2 := Finset.sum_range_succ second n
    rw [h0, add_zero] at h1
    rw [hn, add_zero] at h2
    exact h1.symm.trans h2
  unfold coefficientMass
  simp only [layerStripStepSU2, coeff_smul, coeff_add, coeff_divX, coeff_sub, smul_eq_mul]
  change (∑ j ∈ Finset.range n, (Complex.normSq (c * (A.coeff j + (starRingEnd ℂ g) * B.coeff j)) +
      second (j + 1))) = _
  simp only [Finset.sum_add_distrib, hshift]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => row_mass_rotation (A.coeff j) (B.coeff j) g

/-- The squared coefficient mass in a window containing the input support is invariant
throughout the exact layer-stripping recursion. -/
theorem strip_pair_preserves_coefficient_mass (n : ℕ) (A B : Polynomial ℂ)
    (hA : A.coeff 0 ≠ 0) (hsupport : ∀ j, n ≤ j → A.coeff j = 0 ∧ B.coeff j = 0)
    (k : ℕ) : coefficientMass n (stripPair A B k).1 (stripPair A B k).2 =
      coefficientMass n A B := by
  have support (l j : ℕ) (hj : n ≤ j) :
      (stripPair A B l).1.coeff j = 0 ∧ (stripPair A B l).2.coeff j = 0 := by
    induction l generalizing j with
    | zero => exact hsupport j hj
    | succ l ih =>
      simp only [stripPair, layerStripStepSU2, coeff_smul, coeff_divX, coeff_add,
        coeff_sub, smul_eq_mul]
      have hj' : n ≤ j + 1 := hj.trans (Nat.le_succ j)
      rw [(ih j hj).1, (ih j hj).2, (ih (j + 1) hj').1, (ih (j + 1) hj').2]
      simp
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < ∏ i ∈ Finset.range k, stripScale (stripGamma A B i) :=
      Finset.prod_pos fun i _ => strip_scale_pos (stripGamma A B i)
    have hnonzero : (stripPair A B k).1.coeff 0 ≠ 0 := by
      change a0k A B k ≠ 0
      rw [strip_constant_coefficient_product A B hA]
      exact mul_ne_zero hA (by exact_mod_cast hp.ne')
    exact (layer_step_preserves_coefficient_mass n (stripPair A B k).1 (stripPair A B k).2
      hnonzero (support k n le_rfl).1 (support k n le_rfl).2).trans ih

/-- Lemma 4.1(e) for the exact recursion with unit input coefficient mass. -/
theorem strip_gamma_norm_le (n : ℕ) (A B : Polynomial ℂ)
    (hA : A.coeff 0 ≠ 0) (hsupport : ∀ j, n ≤ j → A.coeff j = 0 ∧ B.coeff j = 0)
    (hmass : coefficientMass n A B = 1) (k : ℕ) :
    ‖stripGamma A B k‖ ≤
      (‖A.coeff 0‖ * ∏ i ∈ Finset.range k, stripScale (stripGamma A B i))⁻¹ := by
  let a := (stripPair A B k).1
  let b := (stripPair A B k).2
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hA ((hsupport 0 (by simp [h])).1))
  have hb : Complex.normSq (b.coeff 0) ≤ 1 := calc
    _ ≤ Complex.normSq (a.coeff 0) + Complex.normSq (b.coeff 0) :=
      le_add_of_nonneg_left (Complex.normSq_nonneg _)
    _ ≤ coefficientMass n a b :=
      Finset.single_le_sum (f := fun j => Complex.normSq (a.coeff j) + Complex.normSq (b.coeff j))
        (fun _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (Finset.mem_range.mpr hn)
    _ = 1 := (strip_pair_preserves_coefficient_mass n A B hA hsupport k).trans hmass
  have hbnorm : ‖b.coeff 0‖ ≤ 1 :=
    le_of_not_gt fun h => (not_lt_of_ge hb) (Complex.one_lt_normSq_iff.mpr h)
  have hp : 0 < ∏ i ∈ Finset.range k, stripScale (stripGamma A B i) :=
    Finset.prod_pos fun i _ => strip_scale_pos (stripGamma A B i)
  have hanorm : ‖a.coeff 0‖ = ‖A.coeff 0‖ * ∏ i ∈ Finset.range k,
      stripScale (stripGamma A B i) := by
    change ‖a0k A B k‖ = _
    rw [strip_constant_coefficient_product A B hA, norm_mul, Complex.norm_of_nonneg hp.le]
  change ‖b.coeff 0 / a.coeff 0‖ ≤ _
  rw [norm_div, hanorm, ← one_div]
  exact div_le_div_of_nonneg_right hbnorm (mul_nonneg (norm_nonneg _) hp.le)

end Qatlib.Papers.InvFFTSU2Ni25.MainResults
