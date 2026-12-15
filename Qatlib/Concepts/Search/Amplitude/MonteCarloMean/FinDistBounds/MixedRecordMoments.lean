/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SharedSettingRecords
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Covariances on finite repeated-setting records

Two scores may use the same measurement record. The off-diagonal contribution
comes from separate shots sharing a setting, while the diagonal contribution
uses the same outcome. The outer groups are drawn independently.
-/

@[expose] public noncomputable section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X S A I : Type} [Fintype X] [Fintype S] [Fintype A]

/-- Covariance of two real scores of one physical record. -/
def recordCov (p : FinDist X) (f g : X → ℝ) : ℝ :=
  p.expect (fun x => f x * g x) - p.expect f * p.expect g

/-- The common record contributes one conditional likelihood to the product. -/
def sameMixed (μ : FinDist S) (p : S → FinDist A) (f g : S → A → ℝ) : ℝ :=
  μ.expect fun u => (p u).expect fun a => f u a * g u a

/-- Two distinct fresh reads contribute a product of conditional means at one setting. -/
def pairMixed (μ : FinDist S) (p : S → FinDist A) (f g : S → A → ℝ) : ℝ :=
  (sharedSettingPair μ p p).expect (fun z => f z.1 z.2.1 * g z.1 z.2.2)

/-- Expectation carries a pointwise sum to the sum of the expectations. -/
private theorem expect_add (p : FinDist X) (f g : X → ℝ) :
    p.expect (fun x => f x + g x) = p.expect f + p.expect g := by
  simp only [FinDist.expect, mul_add, Finset.sum_add_distrib]

/-- Expectation carries a constant scale through the finite sum. -/
private theorem expect_scale (p : FinDist X) (a : ℝ) (f : X → ℝ) :
    p.expect (fun x => a * f x) = a * p.expect f := by
  simp only [FinDist.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expected square of a sum splits into squares and the mixed product. -/
private theorem expect_sq_add (p : FinDist X) (f g : X → ℝ) :
    p.expect (fun x => (f x + g x)^2) =
      p.expect (fun x => f x^2) + p.expect (fun x => g x^2) +
        2 * p.expect (fun x => f x * g x) := by
  have hexpand (x : X) : (f x + g x)^2 = (f x^2 + g x^2) + 2 * (f x * g x) := by ring
  simp only [hexpand, expect_add, expect_scale]

/-- Variance polarizes to covariance on the actual common law. -/
theorem variance_add_cov (p : FinDist X) (f g : X → ℝ) :
    p.variance (fun x => f x + g x) = p.variance f + p.variance g + 2 * recordCov p f g := by
  simp only [recordCov, p.variance_eq_expect_sq_sub, expect_add, expect_sq_add]
  ring

/-- The diagonal covariance is the variance of the score. -/
theorem record_cov_self (p : FinDist X) (f : X → ℝ) :
    recordCov p f f = p.variance f := by
  rw [p.variance_eq_expect_sq_sub]
  simp only [recordCov, pow_two]

/-- The covariance of two scores is symmetric. -/
theorem record_cov_comm (p : FinDist X) (f g : X → ℝ) :
    recordCov p f g = recordCov p g f := by
  simp only [recordCov, mul_comm]

section
omit [Fintype X] [Fintype S] [Fintype A]

/-- Arithmetic averages preserve pointwise addition of scores. -/
private theorem avg_add {K : ℕ} (f g : X → ℝ) (ω : Fin K → X) :
    FinDist.avg (fun x => f x + g x) ω = FinDist.avg f ω + FinDist.avg g ω := by
  simp only [FinDist.avg, Finset.sum_add_distrib, add_div]

/-- The measured average of the per-record score over all independent groups. -/
def groupedMean (f : S → A → ℝ) {M K : ℕ}
    (ω : Fin M → S × (Fin K → A)) : ℝ :=
  FinDist.avg (groupAverage f) ω

/-- The average preserves addition of scores on precisely the same data. -/
theorem grouped_mean_add (f g : S → A → ℝ) {M K : ℕ}
    (ω : Fin M → S × (Fin K → A)) :
    groupedMean (fun u a => f u a + g u a) ω = groupedMean f ω + groupedMean g ω := by
  have h : groupAverage (fun u a => f u a + g u a) =
      fun z : S × (Fin K → A) => groupAverage f z + groupAverage g z := by
    funext z
    exact avg_add (f z.1) (g z.1) z.2
  simp only [groupedMean, h, avg_add]

/-- Averaging preserves a finite sum of scores. -/
private theorem avg_sum [Fintype I] {K : ℕ} (f : I → X → ℝ) (ω : Fin K → X) :
    FinDist.avg (fun x => ∑ i, f i x) ω = ∑ i, FinDist.avg (f i) ω := by
  simp only [FinDist.avg, Finset.sum_div]
  rw [Finset.sum_comm]

/-- A group average preserves a sum of scores on its measured setting and outcomes. -/
theorem group_average_sum [Fintype I] (f : I → S → A → ℝ) {K : ℕ}
    (z : S × (Fin K → A)) :
    groupAverage (fun u a => ∑ i, f i u a) z = ∑ i, groupAverage (f i) z :=
  avg_sum (fun i => f i z.1) z.2

/-- Both levels of the measured average use the same tape for all scores. -/
theorem grouped_mean_sum [Fintype I] (f : I → S → A → ℝ) {M K : ℕ}
    (ω : Fin M → S × (Fin K → A)) :
    groupedMean (fun u a => ∑ i, f i u a) ω = ∑ i, groupedMean (f i) ω := by
  have h : groupAverage (fun u a => ∑ i, f i u a) =
      fun z : S × (Fin K → A) => ∑ i, groupAverage (f i) z := by
    funext z
    exact group_average_sum f z
  simp only [groupedMean, h, avg_sum]

/-- Real scaling commutes with averaging over any fixed finite record list. -/
private theorem avg_scale (a : ℝ) (f : X → ℝ) {K : ℕ} (ω : Fin K → X) :
    FinDist.avg (fun x => a * f x) ω = a * FinDist.avg f ω := by
  simp only [FinDist.avg, Finset.mul_sum, Finset.sum_div, mul_div_assoc]

/-- A fixed coefficient scales the average on an individual setting's shots. -/
theorem group_average_scale (a : ℝ) (f : S → A → ℝ) {K : ℕ}
    (z : S × (Fin K → A)) :
    groupAverage (fun u x => a * f u x) z = a * groupAverage f z :=
  avg_scale a (f z.1) z.2

/-- A fixed coefficient scales each group's score and its full sample mean. -/
theorem grouped_mean_scale (a : ℝ) (f : S → A → ℝ) {M K : ℕ}
    (ω : Fin M → S × (Fin K → A)) :
    groupedMean (fun u x => a * f u x) ω = a * groupedMean f ω := by
  have h : groupAverage (fun u x => a * f u x) =
      fun z : S × (Fin K → A) => a * groupAverage f z := by
    funext z
    exact group_average_scale a f z
  simp only [groupedMean, h, avg_scale]

end

/-- The same-outcome mixed moment polarizes as an ordinary second moment. -/
private theorem same_mixed_add (μ : FinDist S) (p : S → FinDist A) (f g : S → A → ℝ) :
    sameMixed μ p (fun u a => f u a + g u a) (fun u a => f u a + g u a) =
      sameMixed μ p f f + sameMixed μ p g g + 2 * sameMixed μ p f g := by
  simp only [sameMixed, ← pow_two, expect_sq_add, expect_add, expect_scale]

/-- Distinct-outcome mixed moments polarize after taking the conditional means. -/
private theorem pair_mixed_add (μ : FinDist S) (p : S → FinDist A) (f g : S → A → ℝ) :
    pairMixed μ p (fun u a => f u a + g u a) (fun u a => f u a + g u a) =
      pairMixed μ p f f + pairMixed μ p g g + 2 * pairMixed μ p f g := by
  simp only [pairMixed]
  let h := fun u a => f u a + g u a
  change (sharedSettingPair μ p p).expect (fun z => h z.1 z.2.1 * h z.1 z.2.2) = _
  rw [shared_setting_product μ p p h h]
  simp only [h, shared_setting_product, expect_add, ← pow_two, expect_sq_add]

section
variable [DecidableEq S] [DecidableEq A]

/-- Expand the ordinary variance into the two record moments and the squared mean. -/
private theorem grouped_square (μ : FinDist S) (p : S → FinDist A) (f : S → A → ℝ)
    {M K : ℕ} (hm : 0 < M) (hk : 0 < K) :
    (independentSampleLaw (fun _ : Fin M => settingShots μ p K)).variance
      (groupedMean f) =
    (sameMixed μ p f f / K + (1 - 1 / (K : ℝ)) * pairMixed μ p f f -
      (μ.expect (fun u => (p u).expect (f u)))^2) / M := by
  unfold groupedMean sameMixed pairMixed
  simpa only [pow_two] using multi_shot_variance μ p f hm hk

/-- Exact covariance of the two means on the same repeated-setting tape. -/
theorem grouped_record_cov (μ : FinDist S) (p : S → FinDist A) (f g : S → A → ℝ)
    {M K : ℕ} (hm : 0 < M) (hk : 0 < K) :
    let law := independentSampleLaw (fun _ : Fin M => settingShots μ p K)
    recordCov law (groupedMean f) (groupedMean g) =
      (sameMixed μ p f g / K + (1 - 1 / (K : ℝ)) * pairMixed μ p f g -
        μ.expect (fun u => (p u).expect (f u)) * μ.expect (fun u => (p u).expect (g u))) / M := by
  intro law
  have hp := variance_add_cov law (groupedMean f) (groupedMean g)
  rw [← show groupedMean (M := M) (K := K) (fun u a => f u a + g u a) =
    fun ω => groupedMean f ω + groupedMean g ω from funext (grouped_mean_add f g)] at hp
  dsimp only [law] at hp
  rw [grouped_square μ p _ hm hk, grouped_square μ p f hm hk, grouped_square μ p g hm hk,
    same_mixed_add, pair_mixed_add] at hp
  simp only [expect_add] at hp
  linear_combination (-1 / 2 : ℝ) * hp

end

/-- Expectation commutes with summation over a finite list of scores. -/
private theorem expect_sum [Fintype I] (p : FinDist X) (f : I → X → ℝ) :
    p.expect (fun x => ∑ i, f i x) = ∑ i, p.expect (f i) := by
  simp only [FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Covariance is additive over the second argument's finite sum. -/
private theorem record_cov_sum [Fintype I] (p : FinDist X) (f : X → ℝ) (g : I → X → ℝ) :
    recordCov p f (fun x => ∑ j, g j x) = ∑ j, recordCov p f (g j) := by
  simp only [recordCov, Finset.mul_sum, expect_sum, Finset.sum_sub_distrib]

/-- The upper and lower triangles have identical sums by symmetry of covariance. -/
private theorem covariance_triangles {L : ℕ} (p : FinDist X) (f : Fin L → X → ℝ) :
    (∑ i, ∑ j, if j < i then recordCov p (f i) (f j) else 0) =
      ∑ i, ∑ j, if i < j then recordCov p (f i) (f j) else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [record_cov_comm p (f j) (f i)]))

/-- The variance of the sum is the sum of diagonal variances plus twice the
covariances of unordered pairs on the common tape. -/
theorem variance_sum_cov {L : ℕ} (p : FinDist X) (f : Fin L → X → ℝ) :
    p.variance (fun x => ∑ i, f i x) =
      (∑ i, p.variance (f i)) + 2 * (∑ i, ∑ j,
        if i < j then recordCov p (f i) (f j) else 0) := by
  rw [← record_cov_self]
  have rectangular :
      recordCov p (fun x => ∑ i, f i x) (fun x => ∑ i, f i x) =
        ∑ i, ∑ j, recordCov p (f i) (f j) := by
    rw [record_cov_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [record_cov_comm, record_cov_sum]
  rw [rectangular]
  have split (i j : Fin L) : recordCov p (f i) (f j) =
      (if i = j then recordCov p (f i) (f j) else 0) +
      (if i < j then recordCov p (f i) (f j) else 0) +
      (if j < i then recordCov p (f i) (f j) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, (not_lt_of_ge h.le)]
    · subst j
      simp
    · simp [h, h.ne', (not_lt_of_ge h.le)]
  calc
    _ = ∑ i, ∑ j, (
        (if i = j then recordCov p (f i) (f j) else 0) +
        (if i < j then recordCov p (f i) (f j) else 0) +
        (if j < i then recordCov p (f i) (f j) else 0)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        record_cov_self, covariance_triangles]
      ring

/-- The centered, probability-weighted score vector whose squared norm is the variance. -/
private def centeredScore (p : FinDist X) (f : X → ℝ) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x => Real.sqrt (p.prob x) * (f x - p.expect f)

/-- The variance is nonnegative directly from the probability weights. -/
theorem record_var_nonneg (p : FinDist X) (f : X → ℝ) : 0 ≤ p.variance f := by
  exact Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)

/-- The norm of the centered vector is the standard deviation. -/
private theorem centered_norm (p : FinDist X) (f : X → ℝ) :
    ‖centeredScore p f‖ = Real.sqrt (p.variance f) := by
  have hsq : ‖centeredScore p f‖^2 = p.variance f := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [centeredScore, PiLp.toLp_apply, mul_pow, Real.sq_sqrt (p.nonneg _),
      FinDist.variance, FinDist.expect]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Taking a finite sum of scores gives the sum of the centered vectors. -/
private theorem centered_sum [Fintype I] (p : FinDist X) (f : I → X → ℝ) :
    centeredScore p (fun x => ∑ i, f i x) = ∑ i, centeredScore p (f i) := by
  ext x
  have hEval : (∑ i, centeredScore p (f i)) x = ∑ i, centeredScore p (f i) x := by
    change ((WithLp.linearEquiv 2 ℝ (X → ℝ)) (∑ i, centeredScore p (f i))) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hEval]
  simp only [centeredScore, PiLp.toLp_apply, expect_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]

/-- The first bound in equation (30) holds on any finite common record law. -/
theorem variance_sum_le [Fintype I] (p : FinDist X) (f : I → X → ℝ) :
    p.variance (fun x => ∑ i, f i x) ≤ (∑ i, Real.sqrt (p.variance (f i)))^2 := by
  have h := norm_sum_le Finset.univ (fun i => centeredScore p (f i))
  rw [← centered_sum, centered_norm] at h
  simp only [centered_norm] at h
  rw [← Real.sq_sqrt (record_var_nonneg p (fun x => ∑ i, f i x))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- Scaling an observable score scales its variance by the squared coefficient. -/
theorem variance_scale (p : FinDist X) (f : X → ℝ) (a : ℝ) :
    p.variance (fun x => a * f x) = a^2 * p.variance f := by
  unfold FinDist.variance
  rw [expect_scale p a f, ← expect_scale p (a^2) (fun x => (f x - p.expect f)^2)]
  apply congrArg p.expect
  funext x
  ring

/-- The second bound in equation (30), with a common upper bound on
the unscaled per-coordinate variances. -/
theorem weighted_deviation_le [Fintype I] (p : FinDist X) (f : I → X → ℝ) (a : I → ℝ)
    (V : ℝ) (hV : 0 ≤ V) (hb : ∀ i, p.variance (f i) ≤ V) :
    (∑ i, Real.sqrt (p.variance (fun x => a i * f i x)))^2 ≤ (∑ i, |a i|)^2 * V := by
  have hterm (i : I) :
      Real.sqrt (p.variance (fun x => a i * f i x)) ≤ |a i| * Real.sqrt V := by
    rw [variance_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb i)) (abs_nonneg _)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.sum_mul] at hs
  calc
    _ ≤ ((∑ i, |a i|) * Real.sqrt V)^2 := pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hs 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hV]

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
