/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.BosonPermanent
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# Linear optics distributions and complexity models

This module defines beam splitter interferometers, bosonic occupation weights, finite coin
samplers, and rational encodings. It proves unitarity of the beam splitter and interferometer
matrices and bounds dyadic rounding error.

`LoPaccHypothesis` formulates a Gaussian permanent anticoncentration hypothesis, providing a
setting related to [KoehlerLeung2026].

## Main statements

* `loBeamSplitter_mem_unitaryGroup`: unitarity of a beam splitter.
* `loFockDist_eq_of_extendCols`: invariance under unitary completion of the occupied columns.
* `loRoundToDyadicEntry_err`: entrywise dyadic approximation bound.

## References

* [Koehler and Leung, 2026][KoehlerLeung2026]
-/

open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib

set_option autoImplicit false

namespace Qatlib.Concepts.CountingClasses.ClassTransport

open Qatlib

open scoped BigOperators Nat ComplexConjugate

/-- Half the sum of the absolute pointwise differences of two real functions on a finite type. -/
noncomputable def loTvDist {ι : Type} [Fintype ι] (p q : ι → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

/-- The finite total variation expression `loTvDist` is nonnegative. -/
theorem loTvDist_nonneg {ι : Type} [Fintype ι] (p q : ι → ℝ) : 0 ≤ loTvDist p q := by
  unfold loTvDist
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  · norm_num

/-- The finite total variation expression satisfies the triangle inequality. -/
theorem loTvDist_triangle {ι : Type} [Fintype ι] (p q r : ι → ℝ) :
    loTvDist p r ≤ loTvDist p q + loTvDist q r := by
  have h : ∀ i, |p i - r i| ≤ |p i - q i| + |q i - r i| := by
    intro i
    calc |p i - r i| = |(p i - q i) + (q i - r i)| := by congr 1; ring
      _ ≤ |p i - q i| + |q i - r i| := abs_add_le _ _
  have hs : (∑ i, |p i - r i|) ≤ (∑ i, |p i - q i|) + ∑ i, |q i - r i| := by
    have h' := Finset.sum_le_sum
      (s := Finset.univ)
      (f := fun i => |p i - r i|) (g := fun i => |p i - q i| + |q i - r i|)
      (fun i _ => h i)
    rwa [Finset.sum_add_distrib] at h'
  unfold loTvDist
  linarith

/-- Each pointwise absolute difference is at most twice `loTvDist`. -/
theorem loTvDist_apply_le {ι : Type} [Fintype ι] (p q : ι → ℝ) (i₀ : ι) :
    |p i₀ - q i₀| ≤ 2 * loTvDist p q := by
  have h1 : |p i₀ - q i₀| ≤ ∑ i, |p i - q i| :=
    Finset.single_le_sum (f := fun i => |p i - q i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i₀)
  unfold loTvDist
  linarith

/-- The matrix of a beam splitter on modes `i` and `j` with angle `θ` and phase `ph`, extended
by the identity on other modes. -/
noncomputable def loBeamSplitter (m : ℕ) (i j : Fin m) (θ ph : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  if i = j then 1 else Matrix.of fun a b =>
    if a = i ∧ b = i then Complex.ofReal (Real.cos θ)
    else if a = i ∧ b = j then -(Complex.exp (ph * Complex.I) * Complex.ofReal (Real.sin θ))
    else if a = j ∧ b = i then Complex.exp (-(ph * Complex.I)) * Complex.ofReal (Real.sin θ)
    else if a = j ∧ b = j then Complex.ofReal (Real.cos θ)
    else if a = b then 1 else 0

/-- Conjugating the exponential of the imaginary phase negates the phase. -/
private theorem loConjExpIP (ph : ℝ) :
    conj (Complex.exp (ph * Complex.I)) = Complex.exp (-(ph * Complex.I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Conjugating the exponential of the negative imaginary phase yields the positive phase
exponential. -/
private theorem loConjExpIM (ph : ℝ) :
    conj (Complex.exp (-(ph * Complex.I))) = Complex.exp (ph * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- For distinct beam splitter modes, the diagonal entry at `i` is `cos θ`. -/
private theorem loBS_val_ii {m : ℕ} (i j : Fin m) (θ ph : ℝ) (hij : i ≠ j) :
    loBeamSplitter m i j θ ph i i = Complex.ofReal (Real.cos θ) := by
  unfold loBeamSplitter
  rw [ite_eq_right hij, Matrix.of_apply, ite_eq_left ⟨rfl, rfl⟩]

/-- For distinct beam splitter modes, the entry from column `j` to row `i` is `-exp (ph * I) *
sin θ`. -/
private theorem loBS_val_ij {m : ℕ} (i j : Fin m) (θ ph : ℝ) (hij : i ≠ j) :
    loBeamSplitter m i j θ ph i j = -(Complex.exp (ph * Complex.I)
      * Complex.ofReal (Real.sin θ)) := by
  unfold loBeamSplitter
  rw [ite_eq_right hij, Matrix.of_apply, ite_eq_right (fun h => hij h.2.symm), ite_eq_left ⟨rfl, rfl⟩]

/-- For distinct beam splitter modes, the entry from column `i` to row `j` is `exp (-ph * I) *
sin θ`. -/
private theorem loBS_val_ji {m : ℕ} (i j : Fin m) (θ ph : ℝ) (hij : i ≠ j) :
    loBeamSplitter m i j θ ph j i = Complex.exp (-(ph * Complex.I))
      * Complex.ofReal (Real.sin θ) := by
  unfold loBeamSplitter
  rw [ite_eq_right hij, Matrix.of_apply, ite_eq_right (fun h => hij h.1.symm),
    ite_eq_right (fun h => hij h.1.symm), ite_eq_left ⟨rfl, rfl⟩]

/-- For distinct beam splitter modes, the diagonal entry at `j` is `cos θ`. -/
private theorem loBS_val_jj {m : ℕ} (i j : Fin m) (θ ph : ℝ) (hij : i ≠ j) :
    loBeamSplitter m i j θ ph j j = Complex.ofReal (Real.cos θ) := by
  unfold loBeamSplitter
  rw [ite_eq_right hij, Matrix.of_apply, ite_eq_right (fun h => hij h.1.symm),
    ite_eq_right (fun h => hij h.1.symm), ite_eq_right (fun h => hij h.2.symm), ite_eq_left ⟨rfl, rfl⟩]

/-- A row outside the two distinct beam splitter modes agrees with the corresponding identity
row. -/
private theorem loBS_val_off {m : ℕ} (i j : Fin m) (θ ph : ℝ) (hij : i ≠ j) (k c : Fin m)
    (hki : k ≠ i) (hkj : k ≠ j) : loBeamSplitter m i j θ ph k c = if k = c then 1 else 0 := by
  unfold loBeamSplitter
  rw [ite_eq_right hij, Matrix.of_apply, ite_eq_right (fun h => hki h.1), ite_eq_right (fun h => hki h.1),
    ite_eq_right (fun h => hkj h.1), ite_eq_right (fun h => hkj h.1)]

/-- An off diagonal entry in a column outside the two distinct beam splitter modes is zero. -/
private theorem loBS_zero_col {m : ℕ} (i j : Fin m) (θ ph : ℝ) (hij : i ≠ j) (k c : Fin m)
    (hci : c ≠ i) (hcj : c ≠ j) (hkc : k ≠ c) : loBeamSplitter m i j θ ph k c = 0 := by
  unfold loBeamSplitter
  rw [ite_eq_right hij, Matrix.of_apply, ite_eq_right (fun h => hci h.2), ite_eq_right (fun h => hcj h.2),
    ite_eq_right (fun h => hci h.2), ite_eq_right (fun h => hcj h.2), ite_eq_right hkc]

/-- Every beam splitter matrix belongs to the matrix unitary group. -/
theorem loBeamSplitter_mem_unitaryGroup (m : ℕ) (i j : Fin m) (θ ph : ℝ) :
    loBeamSplitter m i j θ ph ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  by_cases hij : i = j
  · rw [hij]
    have h1 : loBeamSplitter m j j θ ph = 1 := by simp [loBeamSplitter]
    rw [h1]
    exact Submonoid.one_mem _
  · rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def]
    have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      rw [pow_two, pow_two] at h
      linarith
    have hsc : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      rw [pow_two, pow_two] at h
      linarith
    have hP : Complex.exp (ph * Complex.I) * Complex.exp (-(ph * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hPm : Complex.exp (-(ph * Complex.I)) * Complex.exp (ph * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    by_cases hai : a = i
    · rw [hai]
      by_cases hbi : b = i
      · rw [hbi]

        have hzero : ∀ k ∈ Finset.univ, k ∉ ({i, j} : Finset (Fin m)) →
            loBeamSplitter m i j θ ph i k * conj (loBeamSplitter m i j θ ph i k) = 0 := by
          intro k _ hk
          have h1 : k ≠ i := fun h => hk (by simp [h])
          have h2 : k ≠ j := fun h => hk (by simp [h])
          rw [loBS_zero_col i j θ ph hij i k h1 h2 (fun h => h1 h.symm)]
          ring
        have hsin : (Complex.exp (ph * Complex.I) * Complex.ofReal (Real.sin θ)) *
            (Complex.exp (-(ph * Complex.I)) * Complex.ofReal (Real.sin θ))
            = Complex.ofReal (Real.sin θ * Real.sin θ) := by
          have hre : (Complex.exp (ph * Complex.I) * Complex.ofReal (Real.sin θ)) *
              (Complex.exp (-(ph * Complex.I)) * Complex.ofReal (Real.sin θ))
              = (Complex.exp (ph * Complex.I) * Complex.exp (-(ph * Complex.I)))
                * (Complex.ofReal (Real.sin θ) * Complex.ofReal (Real.sin θ)) := by ring
          rw [hre, hP, one_mul, Complex.ofReal_mul]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))) hzero,
          Finset.sum_pair hij, loBS_val_ii i j θ ph hij, loBS_val_ij i j θ ph hij,
          Complex.conj_ofReal, map_neg, map_mul, Complex.conj_ofReal,
          loConjExpIP, neg_mul_neg, ← Complex.ofReal_mul, hsin, ← Complex.ofReal_add, hcs,
          Complex.ofReal_one, Matrix.one_apply_eq]
      · by_cases hbj : b = j
        · rw [hbj]

          have hzero : ∀ k ∈ Finset.univ, k ∉ ({i, j} : Finset (Fin m)) →
              loBeamSplitter m i j θ ph i k * conj (loBeamSplitter m i j θ ph j k) = 0 := by
            intro k _ hk
            have h1 : k ≠ i := fun h => hk (by simp [h])
            have h2 : k ≠ j := fun h => hk (by simp [h])
            rw [loBS_zero_col i j θ ph hij i k h1 h2 (fun h => h1 h.symm)]
            ring
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))) hzero,
            Finset.sum_pair hij, loBS_val_ii i j θ ph hij, loBS_val_ji i j θ ph hij,
            loBS_val_ij i j θ ph hij, loBS_val_jj i j θ ph hij,
            map_mul, loConjExpIM, Complex.conj_ofReal, Complex.conj_ofReal,
            Matrix.one_apply_ne hij]
          ring
        · have hzero : ∀ k ∈ Finset.univ,
              loBeamSplitter m i j θ ph i k * conj (loBeamSplitter m i j θ ph b k) = 0 := by
            intro k _
            by_cases hki : k = i
            · rw [hki]
              rw [loBS_val_ii i j θ ph hij, loBS_val_off i j θ ph hij b i hbi hbj, ite_eq_right hbi]
              simp
            · by_cases hkj : k = j
              · rw [hkj]
                rw [loBS_val_ij i j θ ph hij, loBS_val_off i j θ ph hij b j hbi hbj, ite_eq_right hbj]
                simp
              · rw [loBS_zero_col i j θ ph hij i k hki hkj (fun h => hki h.symm)]
                simp
          rw [Finset.sum_eq_zero hzero, Matrix.one_apply_ne (fun h => hbi h.symm)]
    · by_cases haj : a = j
      · rw [haj]
        by_cases hbj : b = j
        · rw [hbj]

          have hzero : ∀ k ∈ Finset.univ, k ∉ ({i, j} : Finset (Fin m)) →
              loBeamSplitter m i j θ ph j k * conj (loBeamSplitter m i j θ ph j k) = 0 := by
            intro k _ hk
            have h1 : k ≠ i := fun h => hk (by simp [h])
            have h2 : k ≠ j := fun h => hk (by simp [h])
            rw [loBS_zero_col i j θ ph hij j k h1 h2 (fun h => h2 h.symm)]
            ring
          have hsin : (Complex.exp (-(ph * Complex.I)) * Complex.ofReal (Real.sin θ)) *
              (Complex.exp (ph * Complex.I) * Complex.ofReal (Real.sin θ))
              = Complex.ofReal (Real.sin θ * Real.sin θ) := by
            have hre : (Complex.exp (-(ph * Complex.I)) * Complex.ofReal (Real.sin θ)) *
                (Complex.exp (ph * Complex.I) * Complex.ofReal (Real.sin θ))
                = (Complex.exp (-(ph * Complex.I)) * Complex.exp (ph * Complex.I))
                  * (Complex.ofReal (Real.sin θ) * Complex.ofReal (Real.sin θ)) := by ring
            rw [hre, hPm, one_mul, Complex.ofReal_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))) hzero,
            Finset.sum_pair hij, loBS_val_ji i j θ ph hij, loBS_val_jj i j θ ph hij,
            map_mul, loConjExpIM, Complex.conj_ofReal, Complex.conj_ofReal,
            hsin, ← Complex.ofReal_mul, ← Complex.ofReal_add, hsc,
            Complex.ofReal_one, Matrix.one_apply_eq]
        · by_cases hbi : b = i
          · rw [hbi]

            have hzero : ∀ k ∈ Finset.univ, k ∉ ({i, j} : Finset (Fin m)) →
                loBeamSplitter m i j θ ph j k * conj (loBeamSplitter m i j θ ph i k) = 0 := by
              intro k _ hk
              have h1 : k ≠ i := fun h => hk (by simp [h])
              have h2 : k ≠ j := fun h => hk (by simp [h])
              rw [loBS_zero_col i j θ ph hij j k h1 h2 (fun h => h2 h.symm)]
              ring
            rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))) hzero,
              Finset.sum_pair hij, loBS_val_ji i j θ ph hij, loBS_val_ii i j θ ph hij,
              loBS_val_jj i j θ ph hij, loBS_val_ij i j θ ph hij,
              Complex.conj_ofReal, map_neg, map_mul, loConjExpIP, Complex.conj_ofReal,
              Matrix.one_apply_ne (fun h => hij h.symm)]
            ring
          · have hzero : ∀ k ∈ Finset.univ,
                loBeamSplitter m i j θ ph j k * conj (loBeamSplitter m i j θ ph b k) = 0 := by
              intro k _
              by_cases hkj : k = j
              · rw [hkj]
                rw [loBS_val_jj i j θ ph hij, loBS_val_off i j θ ph hij b j hbi hbj, ite_eq_right hbj]
                simp
              · by_cases hki : k = i
                · rw [hki]
                  rw [loBS_val_ji i j θ ph hij, loBS_val_off i j θ ph hij b i hbi hbj, ite_eq_right hbi]
                  simp
                · rw [loBS_zero_col i j θ ph hij j k hki hkj (fun h => hkj h.symm)]
                  simp
            rw [Finset.sum_eq_zero hzero, Matrix.one_apply_ne (fun h => hbj h.symm)]
      · by_cases hbi : b = i
        · rw [hbi]

          have hzero : ∀ k ∈ Finset.univ,
              loBeamSplitter m i j θ ph a k * conj (loBeamSplitter m i j θ ph i k) = 0 := by
            intro k _
            by_cases hka : k = a
            · rw [hka]
              rw [loBS_val_off i j θ ph hij a a hai haj, ite_eq_left rfl, one_mul,
                loBS_zero_col i j θ ph hij i a hai haj (fun h => hai h.symm)]
              simp
            · rw [loBS_val_off i j θ ph hij a k hai haj, ite_eq_right (fun h => hka h.symm)]
              simp
          rw [Finset.sum_eq_zero hzero, Matrix.one_apply_ne hai]
        · by_cases hbj : b = j
          · rw [hbj]

            have hzero : ∀ k ∈ Finset.univ,
                loBeamSplitter m i j θ ph a k * conj (loBeamSplitter m i j θ ph j k) = 0 := by
              intro k _
              by_cases hka : k = a
              · rw [hka]
                rw [loBS_val_off i j θ ph hij a a hai haj, ite_eq_left rfl, one_mul,
                  loBS_zero_col i j θ ph hij j a hai haj (fun h => haj h.symm)]
                simp
              · rw [loBS_val_off i j θ ph hij a k hai haj, ite_eq_right (fun h => hka h.symm)]
                simp
            rw [Finset.sum_eq_zero hzero, Matrix.one_apply_ne haj]
          · by_cases hab : a = b
            · rw [← hab]

              have hzero : ∀ k ∈ Finset.univ, k ≠ a →
                  loBeamSplitter m i j θ ph a k * conj (loBeamSplitter m i j θ ph a k) = 0 := by
                intro k _ hka
                rw [loBS_val_off i j θ ph hij a k hai haj, ite_eq_right (fun h => hka h.symm)]
                simp
              rw [Finset.sum_eq_single a hzero (by simp),
                loBS_val_off i j θ ph hij a a hai haj, ite_eq_left rfl,
                Matrix.one_apply_eq]
              simp
            · have hzero : ∀ k ∈ Finset.univ,
                  loBeamSplitter m i j θ ph a k * conj (loBeamSplitter m i j θ ph b k) = 0 := by
                intro k _
                by_cases hka : k = a
                · rw [hka]
                  rw [loBS_val_off i j θ ph hij a a hai haj, ite_eq_left rfl, one_mul,
                    loBS_val_off i j θ ph hij b a hbi hbj, ite_eq_right (fun h => hab h.symm)]
                  simp
                · rw [loBS_val_off i j θ ph hij a k hai haj, ite_eq_right (fun h => hka h.symm)]
                  simp
              rw [Finset.sum_eq_zero hzero, Matrix.one_apply_ne hab]

/-- A finite list of beam splitter mode pairs, angles, and phases. -/
def loInterferometer (m : ℕ) : Type := List (Fin m × Fin m × ℝ × ℝ)

/-- Multiply the beam splitter matrices in execution order, starting from the identity. -/
noncomputable def loInterferometerMatrix (m : ℕ) (G : loInterferometer m) :
    Matrix (Fin m) (Fin m) ℂ :=
  G.foldl (fun acc g => loBeamSplitter m g.1 g.2.1 g.2.2.1 g.2.2.2 * acc) 1

/-- The matrix of every finite interferometer is unitary. -/
theorem loInterferometerMatrix_mem_unitaryGroup (m : ℕ) (G : loInterferometer m) :
    loInterferometerMatrix m G ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  unfold loInterferometerMatrix
  have h : ∀ (init : Matrix (Fin m) (Fin m) ℂ), init ∈ Matrix.unitaryGroup (Fin m) ℂ →
      G.foldl (fun acc g => loBeamSplitter m g.1 g.2.1 g.2.2.1 g.2.2.2 * acc) init
        ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    induction G with
    | nil => intro init hinit; exact hinit
    | cons g G ih =>
        intro init hinit
        exact ih _ (Submonoid.mul_mem _
          (loBeamSplitter_mem_unitaryGroup m g.1 g.2.1 g.2.2.1 g.2.2.2) hinit)
  exact h 1 (Submonoid.one_mem _)

/-- Bosonic occupation weights obtained from the first `n` columns of an `m` by `m` matrix. -/
noncomputable def loFockDist (m n : ℕ) (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ) :
    FockOccupation m n → ℝ :=
  fun S => bosonWeight (U.submatrix id (Fin.castLE hnm)) S

/-- Bosonic occupation weights associated with an `m` by `n` complex matrix. -/
noncomputable def loIsometryDist (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) :
    FockOccupation m n → ℝ :=
  bosonWeight A

/-- A unitary matrix whose first `n` columns equal the specified rectangular matrix `A`. -/
structure LoCompletedUnitary (m n : ℕ) (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℂ) :
    Type where

  U : Matrix (Fin m) (Fin m) ℂ

  unitary : U ∈ Matrix.unitaryGroup (Fin m) ℂ

  extendCols : ∀ (i : Fin m) (j : Fin n), U i (Fin.castLE hnm j) = A i j

/-- A unitary completion yields the same occupation weights as its prescribed first `n` columns. -/
theorem loFockDist_eq_of_extendCols {m n : ℕ} {hnm : n ≤ m} {A : Matrix (Fin m) (Fin n) ℂ}
    (W : LoCompletedUnitary m n hnm A) (S : FockOccupation m n) :
    loFockDist m n hnm W.U S = loIsometryDist m n A S := by
  have h : W.U.submatrix id (Fin.castLE hnm) = A := by
    ext i j
    simpa [Matrix.submatrix_apply] using W.extendCols i j
  simp only [loFockDist, loIsometryDist]
  rw [h]

/-- The occupation weights associated with the matrix of an interferometer. -/
noncomputable def loPhysicalDist (m n : ℕ) (hnm : n ≤ m) (G : loInterferometer m) :
    FockOccupation m n → ℝ :=
  loFockDist m n hnm (loInterferometerMatrix m G)

/-- The physical occupation weights are the Fock weights of the interferometer matrix. -/
theorem loPhysicalDist_eq_loFockDist (m n : ℕ) (hnm : n ≤ m) (G : loInterferometer m)
    (S : FockOccupation m n) :
    loPhysicalDist m n hnm G S = loFockDist m n hnm (loInterferometerMatrix m G) S := rfl

/-- The maximum of the binary size measures of the absolute numerator and denominator of a
rational number. -/
def ratBitSize (q : ℚ) : ℕ := max (Nat.log2 q.num.natAbs + 1) (Nat.log2 q.den + 1)

/-- A rational matrix with every entry satisfying the specified `ratBitSize` bound. -/
structure LoDyadicEncoding (m n b : ℕ) : Type where

  mat : Matrix (Fin m) (Fin n) ℚ

  width : ∀ i j, ratBitSize (mat i j) ≤ b

/-- Round a real number downward to a rational multiple of `2⁻ᵇ`. -/
noncomputable def loRoundToDyadicEntry (b : ℕ) (x : ℝ) : ℚ :=
  ((Int.floor (((2 : ℕ) ^ b : ℝ) * x) : ℤ) : ℚ) / ((2 : ℕ) ^ b : ℚ)

/-- Rounding to denominator `2 ^ b` has absolute error at most `1 / 2 ^ b`. -/
theorem loRoundToDyadicEntry_err (b : ℕ) (x : ℝ) :
    |x - (loRoundToDyadicEntry b x : ℝ)| ≤ 1 / (((2 : ℕ) ^ b : ℝ)) := by
  have hp : (0 : ℝ) < ((2 : ℕ) ^ b : ℝ) := by positivity
  have hfl : ((Int.floor (((2 : ℕ) ^ b : ℝ) * x) : ℤ) : ℝ)
      ≤ ((2 : ℕ) ^ b : ℝ) * x := by exact_mod_cast Int.floor_le _
  have hfu : ((2 : ℕ) ^ b : ℝ) * x
      < ((Int.floor (((2 : ℕ) ^ b : ℝ) * x) : ℤ) : ℝ) + 1 := by
    have h := Int.lt_floor_add_one (((2 : ℕ) ^ b : ℝ) * x)
    exact_mod_cast h
  have hcast : (loRoundToDyadicEntry b x : ℝ)
      = ((Int.floor (((2 : ℕ) ^ b : ℝ) * x) : ℤ) : ℝ) / (((2 : ℕ) ^ b : ℝ)) := by
    rw [loRoundToDyadicEntry, Rat.cast_div]
    simp
  rw [hcast]
  have hdiv : x - ((Int.floor (((2 : ℕ) ^ b : ℝ) * x) : ℤ) : ℝ) / (((2 : ℕ) ^ b : ℝ))
      = ((((2 : ℕ) ^ b : ℝ)) * x - ((Int.floor (((2 : ℕ) ^ b : ℝ) * x) : ℤ) : ℝ))
        / (((2 : ℕ) ^ b : ℝ)) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hp, div_le_iff₀ hp, div_mul_cancel₀ _ (ne_of_gt hp)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Apply dyadic rounding with precision `b` to every entry of a real matrix. -/
noncomputable def loRoundToDyadic (m n b : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => loRoundToDyadicEntry b (A i j)

/-- Map every entry of a rational matrix into the complex numbers. -/
noncomputable def loOfRat (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map (algebraMap ℚ ℂ)

/-- The standard complex Gaussian density `π⁻¹ * exp (-‖z‖²)`. -/
noncomputable def loGaussianDensity (z : ℂ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-(Complex.normSq z))

/-- The product of standard complex Gaussian densities over the entries of a square matrix. -/
noncomputable def loGaussianMatDensity (n : ℕ) (X : Fin n → Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j, loGaussianDensity (X i j)

/-- A uniform power bound on the Gaussian probability that the squared permanent is at most `δ *
n!`, for `0 < δ ≤ 1`. -/
def LoPaccHypothesis : Prop :=
  ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (∫ X : Fin n → Fin n → ℂ,
          (if Complex.normSq (Matrix.permanent (Matrix.of fun i j => X i j))
              ≤ δ * (n ! : ℝ)
            then (1 : ℝ) else 0) * loGaussianMatDensity n X
        ∂MeasureTheory.volume) ≤ c₂ * δ ^ c₁

/-- A finite coin sampler specified by a coin count and a map from coin strings to Fock
occupations. -/
structure LoSampler (m n : ℕ) : Type where

  L : ℕ

  O : (Fin L → Bool) → FockOccupation m n

/-- The occupation probability obtained by uniformly counting the coin strings producing that
occupation. -/
noncomputable def loSamplerDist {m n : ℕ} (Sam : LoSampler m n) (S : FockOccupation m n) : ℝ :=
  (∑ r : (Fin Sam.L → Bool), if Sam.O r = S then (1 : ℝ) else 0) / ((2 : ℕ) ^ Sam.L : ℝ)

/-- Estimator data consisting of a coin count, a query length parameter, and a rational output
function depending on an oracle and the coins. -/
structure LoFbppEstimator (m n : ℕ) : Type where

  q : ℕ

  qlen : ℕ

  out : (List Bool → Bool) → (Fin q → Bool) → ℚ

end Qatlib.Concepts.CountingClasses.ClassTransport
