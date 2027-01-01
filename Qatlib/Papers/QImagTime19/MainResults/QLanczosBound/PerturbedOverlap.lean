/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.StationaryExample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A nonpositive overlap table from a small sample error

The discussion of QLanczos stability on pp. 5 and 12 of
arXiv:1901.07653v3 distinguishes exact Gram matrices from entries
estimated by reusing inexact norms. Change one of three exact
normalization samples by any positive amount. The inferred table
is indefinite although every supplied sample is positive.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.PerturbedOverlap

open Matrix
open scoped ComplexOrder
open EvenTable Trajectory StationaryExample

/-- Keep the first two reciprocal norms and perturb only the last. -/
def samples (δ : ℝ) : Fin 3 → ℝ := ![1,1,1+δ]

/-- Zero perturbation is the exact stationary trajectory, not an
arbitrarily selected singular matrix. -/
theorem exact_samples (τ : ℝ) : samples 0 = factors levels τ ground 1 := by
  funext i
  rw [factors,factor,(fixed τ _).1,norm_ground,inv_one]
  fin_cases i <;> simp [samples]

/-- Every reciprocal norm remains positive and the largest absolute
change from the true data is at most δ. -/
theorem sample_error (τ : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    0 < samples δ i ∧ |samples δ i - factors levels τ ground 1 i| ≤ δ := by
  rw [← exact_samples]
  fin_cases i <;> simp [samples,abs_of_pos hδ,hδ.le]
  linarith

/-- The reconstructed diagonal entries are exactly one despite the error. -/
theorem table_eq {δ : ℝ} (hδ : 0 < δ) :
    overlapTable (m := 1) (samples δ) =
      !![(1:ℂ),1+(δ:ℂ);1+(δ:ℂ),1] := by
  have hn : 1+δ ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [overlapTable,evenTime,EvenTable.midpoint,samples]
  have hn' : 1+(δ : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- A negative quadratic form rules out positive semidefiniteness.
No numerical threshold or floating-point model is assumed. -/
theorem indefinite {δ : ℝ} (hδ : 0 < δ) :
    ¬ (overlapTable (m := 1) (samples δ)).PosSemidef := by
  rw [table_eq hδ]
  intro hp
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg ![(1:ℂ),-1])).1
  change 0 ≤ (star (![(1:ℂ),-1]) ⬝ᵥ
    ((!![(1:ℂ),1+(δ:ℂ);1+(δ:ℂ),1] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(1:ℂ),-1])).re at h
  simp only [dotProduct,mulVec,Fin.sum_univ_two] at h
  norm_num at h
  linarith

/-- No family of states realizes the erroneously reconstructed table as
an exact Gram matrix. -/
theorem not_gram {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (v : Fin 2 → State ι) : overlapTable (m := 1) (samples δ) ≠ gram ℂ v := by
  intro he
  exact indefinite hδ (he.symm ▸ Matrix.posSemidef_gram ℂ v)

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.PerturbedOverlap
