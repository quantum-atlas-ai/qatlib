/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QGaussProc15.MainResults.SourceReadoutModel
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Outcome law for the flagged Gaussian-process readout

[Zhao, Fitzsimons and Fitzsimons, steps 1–5](https://arxiv.org/abs/1512.03929v1)
read the signed ancilla observable after testing two flags. The two
accepted sign outcomes have values `+1` and `-1`, while a rejected flag
has value zero. The three Born weights below sum to one and their signed
expectation equals the source bilinear form for reciprocal rotations.

The scratch register model assumes a supplied eigenvalue label and its
controlled inverse write. The bound for approximate rotations separates
label precision from the input state and phase-estimation circuits.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QGaussProc15.MainResults

namespace Qatlib.Papers.QGaussProc15.MainResults.FlaggedReadout

/-- The real amplitudes in the eigenbasis, split by the data-preparation
flag. Each of the two unscaled input branches has unit squared norm. -/
structure PreparedBranches (n : ℕ) where
  uAccept : Fin n → ℝ
  uReject : Fin n → ℝ
  vAccept : Fin n → ℝ
  vReject : Fin n → ℝ
  norm_u : ∑ j, (uAccept j ^ 2 + uReject j ^ 2) = 1
  norm_v : ∑ j, (vAccept j ^ 2 + vReject j ^ 2) = 1

/-- Write a supplied eigenvalue label into the scratch register, read its
controlled rotation coefficient and reverse the write. -/
def scratchRotation {G : Type*} [AddGroup G] {n : ℕ}
    (label : Fin n → G) (decode : G → ℝ) (j : Fin n) (scratch : G) : G × ℝ :=
  let written := scratch + label j
  (written - label j, decode written)

/-- Writing and reversing the selected eigenvalue label leaves a fresh
scratch register in its initial state while supplying its decoded rotation. -/
theorem scratch_rotation_zero {G : Type*} [AddGroup G] {n : ℕ}
    (label : Fin n → G) (decode : G → ℝ) (j : Fin n) :
    scratchRotation label decode j 0 = (0, decode (label j)) := by
  simp [scratchRotation]

/-- The accepted Born weight of a sign outcome. The factor of two comes
from the equal branch preparation followed by the Hadamard. -/
def signWeight {n : ℕ} (b : PreparedBranches n) (rot : Fin n → ℝ) (positive : Bool) : ℝ :=
  ∑ j, ((b.uAccept j + (if positive then 1 else -1) * (b.vAccept j * rot j)) / 2) ^ 2

/-- The Born weight of either flag failing, summed before the last
Hadamard on the sign register. -/
def rejectedWeight {n : ℕ} (b : PreparedBranches n) (rot : Fin n → ℝ) : ℝ :=
  ∑ j, (b.uReject j ^ 2 + b.vReject j ^ 2 +
    (b.vAccept j * Real.sqrt (1 - rot j ^ 2)) ^ 2) / 2

/-- The accepted sign pair and the rejected flags exhaust the Born weight. -/
theorem outcome_weights_sum {n : ℕ} (b : PreparedBranches n) (rot : Fin n → ℝ)
    (hr : ∀ j, rot j ^ 2 ≤ 1) :
    signWeight b rot true + signWeight b rot false + rejectedWeight b rot = 1 := by
  unfold signWeight rejectedWeight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j, ((b.uAccept j ^ 2 + b.uReject j ^ 2) +
        (b.vAccept j ^ 2 + b.vReject j ^ 2)) / 2 := by
      apply Finset.sum_congr rfl
      intro j _
      norm_num [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hr j))]
      ring
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, b.norm_u, b.norm_v]; norm_num

/-- The finite distribution of the three outcomes. Indices zero and one
are accepted plus and minus, and index two records a rejected flag. -/
def measurementLaw {n : ℕ} (b : PreparedBranches n) (rot : Fin n → ℝ)
    (hr : ∀ j, rot j ^ 2 ≤ 1) : FinDist (Fin 3) where
  prob i := if i = 0 then signWeight b rot true
    else if i = 1 then signWeight b rot false else rejectedWeight b rot
  nonneg i := by
    split_ifs <;> (first | unfold signWeight | unfold rejectedWeight) <;>
      exact Finset.sum_nonneg (fun _ _ => by positivity)
  sum_one := by
    norm_num [Fin.sum_univ_three]
    exact outcome_weights_sum b rot hr

/-- The value of the measured observable at each of its three outcomes. -/
def observableValue (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

/-- The signed expectation equals the overlap of the accepted branches
after applying the inversion coefficients on the second branch. -/
theorem expectation_eq_overlap {n : ℕ} (b : PreparedBranches n) (rot : Fin n → ℝ)
    (hr : ∀ j, rot j ^ 2 ≤ 1) :
    (measurementLaw b rot hr).expect observableValue =
      ∑ j, b.uAccept j * b.vAccept j * rot j := by
  have h : (measurementLaw b rot hr).expect observableValue =
      signWeight b rot true - signWeight b rot false := by
    norm_num [FinDist.expect, measurementLaw, observableValue, Fin.sum_univ_three, sub_eq_add_neg]
  rw [h]
  unfold signWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  norm_num
  ring

/-- Under reciprocal rotations, the actual three-outcome measurement law
has the signed expectation of the source readout. -/
theorem source_outcome_expectation {n : ℕ} (b : PreparedBranches n) (γ β lam : Fin n → ℝ)
    (cu cv c su sv : ℝ) (hsu : 0 < su) (hsv : 0 < sv)
    (hu : b.uAccept = branchAmplitudeU cu su γ)
    (hv : b.vAccept = fun j => cv / Real.sqrt sv * β j)
    (hr : ∀ j, (c / lam j) ^ 2 ≤ 1) :
    (measurementLaw b (fun j => c / lam j) hr).expect observableValue =
      readoutExpectation γ β lam cu cv c su sv := by
  rw [expectation_eq_overlap, readoutExpectation_eq γ β lam cu cv c su sv hsu hsv, hu, hv]
  unfold branchAmplitudeU quadForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv]
  ring

/-- A uniform error in decoded rotations bounds the signed mean error
by that error times the total absolute branch overlap. -/
theorem rotation_precision_error {n : ℕ} (b : PreparedBranches n) (rot approx : Fin n → ℝ)
    (hr : ∀ j, rot j ^ 2 ≤ 1) (ha : ∀ j, approx j ^ 2 ≤ 1) (ε : ℝ)
    (hε : ∀ j, |approx j - rot j| ≤ ε) :
    |(measurementLaw b approx ha).expect observableValue -
        (measurementLaw b rot hr).expect observableValue| ≤
      ε * ∑ j, |b.uAccept j * b.vAccept j| := by
  rw [expectation_eq_overlap, expectation_eq_overlap, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hε j) (abs_nonneg _)

/-- The reciprocal map on spectra bounded below by a positive floor
turns eigenvalue precision into a uniform rotation precision. -/
theorem reciprocal_rotation_error (c d lam μ ε : ℝ) (hc : 0 ≤ c)
    (hd : 0 < d) (hl : d ≤ lam) (hm : d ≤ μ) (hε : |lam - μ| ≤ ε) :
    |c / lam - c / μ| ≤ c * ε / d ^ 2 := by
  have hl0 := hd.trans_le hl
  have hm0 := hd.trans_le hm
  have hfrac : c / lam - c / μ = c * (μ - lam) / (lam * μ) := by
    field_simp [hl0.ne', hm0.ne']
  rw [hfrac, abs_div, abs_mul, abs_of_nonneg hc, abs_sub_comm,
    abs_of_nonneg (mul_nonneg hl0.le hm0.le)]
  have hden : d ^ 2 ≤ lam * μ := by
    rw [pow_two]
    exact mul_le_mul hl hm hd.le hl0.le
  calc
    _ ≤ c * ε / (lam * μ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε hc) (mul_nonneg hl0.le hm0.le)
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg hc ((abs_nonneg _).trans hε)) (sq_pos_of_pos hd) hden

/-- A finite-precision spectrum above a common positive floor gives a
signed readout error bound in the prepared measurement law. -/
theorem spectral_precision_readout_error {n : ℕ} (b : PreparedBranches n)
    (lam approx : Fin n → ℝ) (c d ε : ℝ) (hc : 0 ≤ c) (hd : 0 < d)
    (hl : ∀ j, d ≤ lam j) (ha : ∀ j, d ≤ approx j)
    (hε : ∀ j, |approx j - lam j| ≤ ε)
    (hr : ∀ j, (c / lam j) ^ 2 ≤ 1) (hr' : ∀ j, (c / approx j) ^ 2 ≤ 1) :
    |(measurementLaw b (fun j => c / approx j) hr').expect observableValue -
        (measurementLaw b (fun j => c / lam j) hr).expect observableValue| ≤
      (c * ε / d ^ 2) * ∑ j, |b.uAccept j * b.vAccept j| := by
  apply rotation_precision_error b _ _ hr hr'
  intro j
  exact reciprocal_rotation_error c d (approx j) (lam j) ε hc hd (ha j) (hl j) (hε j)

end Qatlib.Papers.QGaussProc15.MainResults.FlaggedReadout
