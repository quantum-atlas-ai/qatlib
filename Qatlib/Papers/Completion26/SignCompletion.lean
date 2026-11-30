/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-polynomial influence from a sign completion

[HuffstutlerMiloschewskyPodder2026], Appendix A, thresholds the centered
function at one quarter of its variance. Agreement on most of that
domain gives a covariance lower bound. The proof then combines the
completion query estimate with the covariance inequality in Lemma 6
to obtain the squared constant behind Theorem 7.

[Paper](https://arxiv.org/pdf/2611.12795v1)
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.Completion26

/-- The Boolean cube with its uniform distribution. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Uniform mean on the cube. -/
noncomputable def cubeMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (Cube n) : ℝ)

private theorem cube_card_pos (n : ℕ) : (0 : ℝ) < Fintype.card (Cube n) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))

private theorem mean_const (n : ℕ) (a : ℝ) : cubeMean (fun _ : Cube n => a) = a := by
  simp only [cubeMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (cube_card_pos n).ne'

private theorem mean_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeMean f ≤ cubeMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (cube_card_pos n).le

private theorem mean_sub {n : ℕ} (f g : Cube n → ℝ) :
    cubeMean (fun x => f x - g x) = cubeMean f - cubeMean g := by
  simp only [cubeMean, Finset.sum_sub_distrib, sub_div]

private theorem mean_scale {n : ℕ} (a : ℝ) (f : Cube n → ℝ) :
    cubeMean (fun x => a * f x) = a * cubeMean f := by
  simp only [cubeMean, ← Finset.mul_sum, mul_div_assoc]

/-- The centered value used to define the partial sign predicate. -/
noncomputable def centered {n : ℕ} (p : Cube n → ℝ) (x : Cube n) : ℝ :=
  p x - cubeMean p

/-- Variance of the source function under the uniform distribution. -/
noncomputable def variance {n : ℕ} (p : Cube n → ℝ) : ℝ :=
  cubeMean fun x => centered p x ^ 2

/-- The signed output of a Boolean completion. -/
def signedBit (b : Bool) : ℝ := if b then 1 else -1

/-- The thresholded sign task is wrong only on its domain and at a mismatched sign. -/
noncomputable def disagreementFlag {n : ℕ} (p : Cube n → ℝ) (F : Cube n → Bool)
    (x : Cube n) : ℝ :=
  if variance p / 4 ≤ |centered p x| ∧ F x ≠ decide (0 < centered p x) then 1 else 0

/-- Mass of the disagreement set on the entire cube. -/
noncomputable def disagreementMass {n : ℕ} (p : Cube n → ℝ) (F : Cube n → Bool) : ℝ :=
  cubeMean (disagreementFlag p F)

/-- Covariance of the source and the signed completion. -/
noncomputable def covariance {n : ℕ} (p : Cube n → ℝ) (F : Cube n → Bool) : ℝ :=
  cubeMean fun x => centered p x * signedBit (F x)

/-- Appendix A uses the full squared difference under a single bit flip. -/
noncomputable def influence {n : ℕ} (p : Cube n → ℝ) (i : Fin n) : ℝ :=
  cubeMean fun x => (p x - p (Function.update x i (!x i))) ^ 2

private theorem signed_ge_neg_abs (z : ℝ) (b : Bool) : -|z| ≤ z * signedBit b := by
  cases b
  · simpa [signedBit] using neg_le_neg (le_abs_self z)
  · simpa [signedBit] using neg_abs_le z

private theorem signed_eq_abs (z : ℝ) (b : Bool) (h : b = decide (0 < z)) :
    z * signedBit b = |z| := by
  rw [h]
  by_cases hz : 0 < z
  · simp [signedBit, hz, abs_of_pos hz]
  · simp [signedBit, hz, abs_of_nonpos (le_of_not_gt hz)]

/-- The thresholded sign agreement condition implies the covariance bound in Theorem 7. -/
theorem covariance_lower_of_completion {n : ℕ} (p : Cube n → ℝ) (F : Cube n → Bool)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hbad : disagreementMass p F ≤ variance p / 16) :
    3 * variance p / 8 ≤ covariance p F := by
  have hμ₀ : 0 ≤ cubeMean p := by
    simpa only [mean_const] using (mean_mono fun x => (hp x).1)
  have hμ₁ : cubeMean p ≤ 1 := by
    simpa only [mean_const] using (mean_mono fun x => (hp x).2)
  have hpoint (x : Cube n) :
      centered p x ^ 2 - variance p / 2 - 2 * disagreementFlag p F x ≤
        centered p x * signedBit (F x) := by
    let z := centered p x
    have hz : |z| ≤ 1 := by
      apply abs_le.mpr
      show -(1 : ℝ) ≤ p x - cubeMean p ∧ p x - cubeMean p ≤ 1
      exact ⟨by linarith [(hp x).1], by linarith [(hp x).2]⟩
    have hsq : z ^ 2 ≤ |z| := by
      rw [← sq_abs z]
      nlinarith [mul_nonneg (abs_nonneg z) (sub_nonneg.mpr hz)]
    have hv : 0 ≤ variance p := by
      unfold variance
      simpa only [mean_const] using
        (mean_mono fun y : Cube n => sq_nonneg (centered p y))
    change z ^ 2 - variance p / 2 - 2 * disagreementFlag p F x ≤ z * signedBit (F x)
    by_cases hdom : variance p / 4 ≤ |z|
    · by_cases hcorrect : F x = decide (0 < z)
      · have hf : disagreementFlag p F x = 0 := by
          change (if variance p / 4 ≤ |z| ∧ F x ≠ decide (0 < z) then (1 : ℝ) else 0) = 0
          simp [hcorrect]
        rw [hf, signed_eq_abs z (F x) hcorrect]
        linarith
      · have hf : disagreementFlag p F x = 1 := by
          change (if variance p / 4 ≤ |z| ∧ F x ≠ decide (0 < z) then (1 : ℝ) else 0) = 1
          simp [hdom, hcorrect]
        rw [hf]
        linarith [signed_ge_neg_abs z (F x)]
    · have hf : disagreementFlag p F x = 0 := by
        change (if variance p / 4 ≤ |z| ∧ F x ≠ decide (0 < z) then (1 : ℝ) else 0) = 0
        simp [hdom]
      rw [hf]
      linarith [signed_ge_neg_abs z (F x), lt_of_not_ge hdom]
  have hm :
      variance p - variance p / 2 - 2 * disagreementMass p F ≤ covariance p F := by
    simpa only [mean_sub, mean_const, mean_scale, variance, disagreementMass, covariance]
      using (mean_mono hpoint)
  linarith

/-- The finite completion and covariance estimates imply the influence bound.
The query budget and the coordinate form of the covariance inequality are explicit inputs. -/
theorem influence_bound_of_completion {n : ℕ} (p : Cube n → ℝ) (F : Cube n → Bool)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hv : 0 < variance p)
    (hbad : disagreementMass p F ≤ variance p / 16)
    (d K D : ℝ)
    (hbudget : D ≤ K * d ^ 6 / variance p ^ 5)
    (hcov : ∃ i, |covariance p F| ≤ D / 2 * Real.sqrt (influence p i)) :
    ∃ i, 9 * variance p ^ 12 ≤ 16 * K ^ 2 * d ^ 12 * influence p i := by
  obtain ⟨i, hi⟩ := hcov
  refine ⟨i, ?_⟩
  let v := variance p
  let s := Real.sqrt (influence p i)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hI : 0 ≤ influence p i := by
    unfold influence
    simpa only [mean_const] using
      (mean_mono fun x : Cube n => sq_nonneg (p x - p (Function.update x i (!x i))))
  have hfirst : 3 * v / 4 ≤ D * s := by
    have h := (covariance_lower_of_completion p F hp hbad).trans
      ((le_abs_self _).trans hi)
    change 3 * v / 8 ≤ D / 2 * s at h
    linarith
  have hscaled : 3 * v / 4 ≤ K * d ^ 6 * s / v ^ 5 := by
    calc
      3 * v / 4 ≤ (K * d ^ 6 / v ^ 5) * s :=
        hfirst.trans (mul_le_mul_of_nonneg_right hbudget hs)
      _ = _ := by ring
  have hcross := (le_div_iff₀ (pow_pos hv 5)).mp hscaled
  have hbase : 3 * v ^ 6 ≤ 4 * K * d ^ 6 * s := by nlinarith
  have hsq : (3 * v ^ 6) ^ 2 ≤ (4 * K * d ^ 6 * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  calc
    9 * v ^ 12 = (3 * v ^ 6) ^ 2 := by ring
    _ ≤ (4 * K * d ^ 6 * s) ^ 2 := hsq
    _ = 16 * K ^ 2 * d ^ 12 * influence p i := by
      rw [mul_pow, show s ^ 2 = influence p i from Real.sq_sqrt hI]
      ring

end Qatlib.Papers.Completion26
