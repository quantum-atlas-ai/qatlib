/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ZeroSumGibbs23.MainResults.MirrorCore
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Pathwise mirror descent for sampled matrix games

[BoulandEtAl2023], Proposition 3, bounds the duality gap of the average Gibbs
strategies in Algorithm 1. We prove the finite-history regret bound through the
log partition function, then obtain the pathwise inequality (11) using a second
Gibbs trajectory driven by the difference between true and sampled gains.
The row player maximizes the payoff and the column player minimizes it, as in
Appendix A. The residual remains explicit for each sample history, and its
one-round mean is bounded when both sampling laws are close in ℓ¹.

[arXiv:2301.03763v1](https://arxiv.org/abs/2301.03763v1)
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open Qatlib.Papers.ZeroSumGibbs23.MainResults.Model
open Qatlib.Papers.ZeroSumGibbs23.MainResults.MirrorCore

namespace Qatlib.Papers.ZeroSumGibbs23.MainResults.SampledMirrorDescent

variable {m n : ℕ}

/-- The expected gain of a finite strategy against a vector of gains. -/
def meanGain (p g : Fin n → ℝ) : ℝ := ∑ i, p i * g i

/-- The cumulative gain scores before round `t`, scaled by the learning rate. -/
def gainScores (η : ℝ) (g : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  fun i => η * ∑ s ∈ range t, g s i

/-- The Gibbs strategy for the cumulative gains strictly before round `t`. -/
def gainStrategy (η : ℝ) (g : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  gibbsP (gainScores η g t)

/-- A gain vector with entries in `[-B,B]` increases the log partition
function by at most its Gibbs mean times `η` plus `η²B²/2`. -/
theorem log_partition_step (hn : 0 < n) (w g : Fin n → ℝ) (η : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ i, |g i| ≤ B) :
    Real.log (gibbsZ (fun i => w i + η * g i)) - Real.log (gibbsZ w) ≤
      η * meanGain (gibbsP w) g + η ^ 2 * B ^ 2 / 2 := by
  let : MeasurableSpace (Fin n) := ⊤
  let : DiscreteMeasurableSpace (Fin n) := ⟨fun _ => trivial⟩
  let μ : Measure (Fin n) := Measure.sum fun i =>
    ENNReal.ofReal (gibbsP w i) • Measure.dirac i
  have hμ (f : Fin n → ℝ) : ∫ i, f i ∂μ = meanGain (gibbsP w) f := by
    unfold μ meanGain
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_ofReal (gibbsP_nonneg w hn i), smul_eq_mul]
  let : IsProbabilityMeasure μ := ⟨by
    change Measure.sum _ Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gibbsP_nonneg w hn i),
      gibbsP_sum w hn, ENNReal.ofReal_one]⟩
  have hmgf := (hasSubgaussianMGF_of_mem_Icc
    (μ := μ) (X := g) (a := -B) (b := B)
    (Measurable.of_discrete.aemeasurable)
    (Filter.Eventually.of_forall fun i => abs_le.mp (hg i))).mgf_le η
  rw [← Real.log_div (gibbsZ_pos _ hn).ne' (gibbsZ_pos _ hn).ne', Real.log_le_iff_le_exp
    (div_pos (gibbsZ_pos _ hn) (gibbsZ_pos _ hn))]
  have hratio :
      gibbsZ (fun i => w i + η * g i) / gibbsZ w =
        Real.exp (η * meanGain (gibbsP w) g) *
          mgf (fun i => g i - ∫ j, g j ∂μ) μ η := by
    rw [mgf, hμ, hμ]
    change _ = Real.exp (η * meanGain (gibbsP w) g) *
      ∑ i, gibbsP w i * Real.exp (η * (g i - meanGain (gibbsP w) g))
    rw [Finset.mul_sum, gibbsZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.exp_add, show η * g i =
      η * meanGain (gibbsP w) g + η * (g i - meanGain (gibbsP w) g) by ring,
      Real.exp_add]
    simp only [gibbsP]
    ring
  rw [hratio, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  convert hmgf using 2
  rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_two, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  ring

/-- Cumulative external regret against any pure action is bounded by
`log(n)/η + TηB²/2` for Gibbs strategies with zero initial scores.
The bound is uniform over the comparator and holds for every gain history
bounded coordinatewise by `B` through round `T-1`. -/
theorem cumulative_regret (hn : 0 < n) {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B)
    (g : ℕ → Fin n → ℝ) (T : ℕ) (hg : ∀ t < T, ∀ i, |g t i| ≤ B) :
    ∀ i, (∑ t ∈ range T, (g t i - meanGain (gainStrategy η g t) (g t))) ≤
      Real.log (n : ℝ) / η + (T : ℝ) * η * B ^ 2 / 2 := by
  have telescope (k : ℕ) (hk : k ≤ T) :
      Real.log (gibbsZ (gainScores η g k)) ≤ Real.log (n : ℝ) +
        η * (∑ t ∈ range k, meanGain (gainStrategy η g t) (g t)) +
        (k : ℝ) * (η ^ 2 * B ^ 2 / 2) := by
    induction k with
    | zero => simp [gainScores, gibbsZ]
    | succ k ih =>
      have hs : gainScores η g (k + 1) = fun i => gainScores η g k i + η * g k i := by
        funext i
        simp [gainScores, sum_range_succ, mul_add]
      have hstep := log_partition_step hn (gainScores η g k) (g k) η hB
        (hg k (by omega))
      rw [← hs] at hstep
      change _ ≤ η * meanGain (gainStrategy η g k) (g k) + _ at hstep
      rw [sum_range_succ, Nat.cast_succ, mul_add, add_mul, one_mul]
      linarith [ih (by omega)]
  intro i
  have hsingle : Real.exp (gainScores η g T i) ≤ gibbsZ (gainScores η g T) :=
    single_le_sum (fun j _ => Real.exp_nonneg (gainScores η g T j)) (mem_univ i)
  have hscore := Real.log_le_log (Real.exp_pos _) hsingle
  rw [Real.log_exp] at hscore
  change η * (∑ t ∈ range T, g t i) ≤ _ at hscore
  rw [sum_sub_distrib, sub_le_iff_le_add]
  calc
    (∑ t ∈ range T, g t i) ≤ Real.log (gibbsZ (gainScores η g T)) / η := by
      exact (le_div_iff₀ hη).mpr (by simpa [mul_comm] using hscore)
    _ ≤ (Real.log (n : ℝ) + η * (∑ t ∈ range T, meanGain (gainStrategy η g t) (g t)) +
      (T : ℝ) * (η ^ 2 * B ^ 2 / 2)) / η :=
      div_le_div_of_nonneg_right (telescope T le_rfl) hη.le
    _ = _ := by field_simp; ring

/-- The row player's sampled gain vector in Algorithm 1. -/
def rowGain (A : Matrix (Fin m) (Fin n) ℝ) (cols : ℕ → Fin n) (t : ℕ) (i : Fin m) : ℝ :=
  A i (cols t)

/-- The column player's sampled gain vector, the negative of its sampled payoff. -/
def colGain (A : Matrix (Fin m) (Fin n) ℝ) (rows : ℕ → Fin m) (t : ℕ) (j : Fin n) : ℝ :=
  -A (rows t) j

/-- The row player's true gain minus the sampled gain, driving the auxiliary strategy. -/
def rowGainError (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) (rows : ℕ → Fin m)
    (cols : ℕ → Fin n) (t : ℕ) (i : Fin m) : ℝ :=
  rowSum A (gainStrategy η (colGain A rows) t) i - rowGain A cols t i

/-- The column player's true gain minus the sampled gain, driving the auxiliary strategy. -/
def colGainError (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) (rows : ℕ → Fin m)
    (cols : ℕ → Fin n) (t : ℕ) (j : Fin n) : ℝ :=
  -colSum A (gainStrategy η (rowGain A cols) t) j - colGain A rows t j

/-- The per-round residual in the pathwise convergence bound, pairing each
gain error with the auxiliary strategy minus the actual strategy. -/
def mirrorResidual (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) (rows : ℕ → Fin m)
    (cols : ℕ → Fin n) (t : ℕ) : ℝ :=
  let er := rowGainError A η rows cols
  let ec := colGainError A η rows cols
  meanGain (fun i => gainStrategy η er t i - gainStrategy η (rowGain A cols) t i) (er t) +
    meanGain (fun j => gainStrategy η ec t j - gainStrategy η (colGain A rows) t j) (ec t)

/-- For every history of sampled row and column actions, the duality gap of
the average Gibbs strategies is at most `2 log(mn)/(ηT) + 5η` plus the average
auxiliary-trajectory residual. This is the pathwise bound in [BoulandEtAl2023],
Proposition 3, equation (11), stated for all mixed comparators via
`Qatlib.Papers.ZeroSumGibbs23.MainResults.Model.ApproxNE`. -/
theorem sampled_mirror_duality_gap (A : Matrix (Fin m) (Fin n) ℝ)
    (hm : 0 < m) (hn : 0 < n) (hA : MaxEntryBound A 1)
    {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    (rows : ℕ → Fin m) (cols : ℕ → Fin n) :
    ApproxNE A
      (2 * Real.log ((m : ℝ) * (n : ℝ)) / (η * T) + 5 * η +
        (∑ t ∈ range T, mirrorResidual A η rows cols t) / T)
      (avgVec fun t : Fin T => gainStrategy η (rowGain A cols) t)
      (avgVec fun t : Fin T => gainStrategy η (colGain A rows) t) := by
  let u := gainStrategy η (rowGain A cols)
  let v := gainStrategy η (colGain A rows)
  let er := rowGainError A η rows cols
  let ec := colGainError A η rows cols
  have hu (t : ℕ) : IsDist (u t) := gibbsP_isDist _ hm
  have hv (t : ℕ) : IsDist (v t) := gibbsP_isDist _ hn
  have hrow (t : ℕ) (i : Fin m) : |er t i| ≤ 2 := by
    change |rowSum A (v t) i - A i (cols t)| ≤ 2
    obtain ⟨hl, hu⟩ := abs_le.mp (row_abs_le_one A hA (hv t) i)
    obtain ⟨hl', hu'⟩ := abs_le.mp (hA i (cols t))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcol (t : ℕ) (j : Fin n) : |ec t j| ≤ 2 := by
    have hc : |colSum A (u t) j| ≤ 1 := by
      simpa [rowSum, colSum, Matrix.transpose_apply] using
        row_abs_le_one A.transpose (fun j i => hA i j) (hu t) j
    change |-colSum A (u t) j - -A (rows t) j| ≤ 2
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    obtain ⟨hl', hu'⟩ := abs_le.mp (hA (rows t) j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have rr := cumulative_regret hm hη (B := 1) (by norm_num) (rowGain A cols) T
    (fun t _ i => hA i (cols t))
  have rc := cumulative_regret hn hη (B := 1) (by norm_num) (colGain A rows) T
    (fun t _ j => by simpa [colGain] using hA (rows t) j)
  have re := cumulative_regret hm hη (B := 2) (by norm_num) er T (fun t _ => hrow t)
  have ce := cumulative_regret hn hη (B := 2) (by norm_num) ec T (fun t _ => hcol t)
  apply approxNE_of_pure (isDist_avg hT (fun t => hu t))
    (isDist_avg hT (fun t => hv t)) hm hn
  intro i j
  -- Move each time average outside the corresponding pure best-response payoff.

  have hrowAvg : rowSum A (avgVec fun t : Fin T => v t) i =
      (∑ t ∈ range T, rowSum A (v t) i) / T := by
    simp only [rowSum, avgVec, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun t => ∑ k, A i k * v t k) T
  have hcolAvg : colSum A (avgVec fun t : Fin T => u t) j =
      (∑ t ∈ range T, colSum A (u t) j) / T := by
    simp only [colSum, avgVec, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun t => ∑ k, A k j * u t k) T
  have hdecomp (t : ℕ) :
      rowSum A (v t) i - colSum A (u t) j =
        (rowGain A cols t i - meanGain (u t) (rowGain A cols t)) +
        (colGain A rows t j - meanGain (v t) (colGain A rows t)) +
        (er t i - meanGain (gainStrategy η er t) (er t)) +
        (ec t j - meanGain (gainStrategy η ec t) (ec t)) +
        mirrorResidual A η rows cols t := by
    have hcancel :
        meanGain (u t) (fun i => rowSum A (v t) i) +
          meanGain (v t) (fun j => -colSum A (u t) j) = 0 := by
      have hp := payoff_eq_sum_mul_row A (u t) (v t)
      rw [payoff_eq_sum_mul_col] at hp
      simp only [meanGain, mul_neg, sum_neg_distrib, ← hp]
      rw [show (∑ j, colSum A (u t) j * v t j) = ∑ j, v t j * colSum A (u t) j from
        sum_congr rfl fun j _ => mul_comm _ _, add_neg_cancel]
    change _ = _ + _ + _ + _ +
      (meanGain (fun k => gainStrategy η er t k - u t k) (er t) +
        meanGain (fun k => gainStrategy η ec t k - v t k) (ec t))
    simp only [meanGain, sub_mul, sum_sub_distrib]
    have hru : ∑ k, u t k * er t k =
        (∑ k, u t k * rowSum A (v t) k) - ∑ k, u t k * rowGain A cols t k := by
      simp only [er, rowGainError, mul_sub, sum_sub_distrib, v]
    have hcv : ∑ k, v t k * ec t k =
        (∑ k, v t k * -colSum A (u t) k) - ∑ k, v t k * colGain A rows t k := by
      simp only [ec, colGainError, mul_sub, sum_sub_distrib, u]
    rw [hru, hcv]
    change _ = _ + _ + (rowSum A (v t) i - rowGain A cols t i - _) +
      (-colSum A (u t) j - colGain A rows t j - _) + _
    unfold meanGain at hcancel
    linarith
  rw [hrowAvg, hcolAvg, ← sub_div, ← sum_sub_distrib]
  simp_rw [hdecomp, sum_add_distrib]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hr := rr i
  have hc := rc j
  have hre := re i
  have hce := ce j
  rw [Real.log_mul hmR.ne' hnR.ne']
  apply (div_le_iff₀ hTR).mpr
  have hscale :
      (2 * (Real.log (m : ℝ) + Real.log (n : ℝ)) / (η * T) + 5 * η +
        (∑ t ∈ range T, mirrorResidual A η rows cols t) / T) * T =
      2 * (Real.log (m : ℝ) + Real.log (n : ℝ)) / η +
        5 * η * T + ∑ t ∈ range T, mirrorResidual A η rows cols t := by
    field_simp [hη.ne', hTR.ne']
  rw [hscale, mul_add, add_div]
  change (∑ t ∈ range T, (rowGain A cols t i - meanGain (u t) (rowGain A cols t))) ≤ _ at hr
  change (∑ t ∈ range T, (colGain A rows t j - meanGain (v t) (colGain A rows t))) ≤ _ at hc
  simp only [div_eq_mul_inv] at hr hc hre hce ⊢
  linarith

/-- At a fixed round, if each sampling law is within `δ` in ℓ¹ of the actual
Gibbs strategy, the mean of the residual paired with the auxiliary strategies
is at most `4δ`. The sum uses the two sampling marginals. This proves the
conditional drift estimate used after equation (11) in [BoulandEtAl2023],
Proposition 3, for given actual and auxiliary simplex points. -/
theorem mean_mirror_residual_le (A : Matrix (Fin m) (Fin n) ℝ) (hA : MaxEntryBound A 1)
    {u uAux uSample : Fin m → ℝ} {v vAux vSample : Fin n → ℝ}
    (hu : IsDist u) (huAux : IsDist uAux) (huSample : IsDist uSample)
    (hv : IsDist v) (hvAux : IsDist vAux) (hvSample : IsDist vSample)
    {δ : ℝ} (hdu : l1Norm (fun i => u i - uSample i) ≤ δ)
    (hdv : l1Norm (fun j => v j - vSample j) ≤ δ) :
    (∑ j, vSample j * meanGain (fun i => uAux i - u i)
      (fun i => rowSum A v i - A i j)) +
    (∑ i, uSample i * meanGain (fun j => vAux j - v j)
      (fun j => -colSum A u j + A i j)) ≤ 4 * δ := by
  have one_side {k l : ℕ} (B : Matrix (Fin k) (Fin l) ℝ) (hB : MaxEntryBound B 1)
      {p pAux : Fin k → ℝ} {q qSample : Fin l → ℝ}
      (hp : IsDist p) (hpAux : IsDist pAux) (hqSample : IsDist qSample)
      (hd : l1Norm (fun j => q j - qSample j) ≤ δ) :
      (∑ j, qSample j * meanGain (fun i => pAux i - p i)
        (fun i => rowSum B q i - B i j)) ≤ 2 * δ := by
    have hg (i : Fin k) : |rowSum B q i - rowSum B qSample i| ≤ δ :=
      gradient_error B.transpose (fun j i => hB i j) q qSample hd i
    have hmean (i : Fin k) :
        (∑ j, qSample j * (rowSum B q i - B i j)) =
          rowSum B q i - rowSum B qSample i := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hqSample.2, one_mul]
      congr 1
      exact sum_congr rfl fun j _ => mul_comm _ _
    simp only [meanGain, mul_sum]
    rw [sum_comm]
    calc
      (∑ i, ∑ j, qSample j * ((pAux i - p i) * (rowSum B q i - B i j))) =
          ∑ i, (pAux i - p i) * (rowSum B q i - rowSum B qSample i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← hmean i, mul_sum]
        exact sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ ≤ ∑ i, (pAux i + p i) * δ := by
        refine sum_le_sum fun i _ => ?_
        calc
          _ ≤ |(pAux i - p i) * (rowSum B q i - rowSum B qSample i)| := le_abs_self _
          _ ≤ (pAux i + p i) * δ := by
            rw [abs_mul]
            exact mul_le_mul
              (abs_le.mpr ⟨by linarith [hpAux.1 i], by linarith [hp.1 i]⟩)
              (hg i) (abs_nonneg _) (add_nonneg (hpAux.1 i) (hp.1 i))
      _ = _ := by rw [← sum_mul, sum_add_distrib, hpAux.2, hp.2]; norm_num
  have hr := one_side A hA hu huAux hvSample hdv
  have hc := one_side (-A.transpose) (fun j i => by
      change |-A i j| ≤ 1
      simpa only [abs_neg] using hA i j)
    hv hvAux huSample hdu
  have hneg (j : Fin n) : rowSum (-A.transpose) u j = -colSum A u j := by
    simp only [rowSum, colSum, Matrix.neg_apply, Matrix.transpose_apply, neg_mul, sum_neg_distrib]
  simp only [hneg, Matrix.neg_apply, Matrix.transpose_apply, sub_neg_eq_add] at hc
  linarith

end Qatlib.Papers.ZeroSumGibbs23.MainResults.SampledMirrorDescent
