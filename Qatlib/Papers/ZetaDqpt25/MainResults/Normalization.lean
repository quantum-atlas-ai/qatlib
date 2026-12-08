/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Zero-time normalization of the probe coherence

At inverse temperature (1/2) and zero time, Eq. (2) of arXiv:2511.11199v1 is
a real signed sum divided by the thermal partition function. Eq. (3) scales
the coherence by that partition function before taking the limit.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped BigOperators Topology

namespace Qatlib.Papers.ZetaDqpt25.MainResults

/-- The thermal weight of the physical level `n + 1` at inverse temperature `1/2`. -/
noncomputable def midpointWeight (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹

/-- The finite zero-time partition function at inverse temperature `1/2`. -/
noncomputable def midpointPartition (N : ℕ) : ℝ := ∑ n ∈ range N, midpointWeight n

/-- The signed numerator of Eq. (2) at inverse temperature `1/2` and zero time. -/
noncomputable def midpointNumerator (N : ℕ) : ℝ := -(∑ n ∈ range N, (-1 : ℝ) ^ n * midpointWeight n)

/-- The normalized zero-time coherence of Eq. (2) at inverse temperature `1/2`. -/
noncomputable def midpointCoherence (N : ℕ) : ℝ := midpointNumerator N / midpointPartition N

/-- The square-root weight is the physical inverse-temperature power of the level. -/
theorem midpoint_weight_eq_rpow (n : ℕ) :
    midpointWeight n = ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
  rw [midpointWeight, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]

/-- The thermal weights decrease with the level index. -/
private theorem midpoint_weight_antitone : Antitone midpointWeight := by
  intro n m hnm
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hnm))

/-- The thermal weights are positive at every finite level. -/
private theorem midpoint_weight_pos (n : ℕ) : 0 < midpointWeight n :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The positive-sign alternating sum preceding the overall minus sign in Eq. (2). -/
private noncomputable def alt (N : ℕ) : ℝ := ∑ n ∈ range N, (-1 : ℝ) ^ n * midpointWeight n

/-- Adding the next term to an even-length sum adds a positive weight. -/
private theorem alt_even_step (k : ℕ) : alt (2 * k + 1) = alt (2 * k) + midpointWeight (2 * k) := by
  rw [alt, sum_range_succ]
  simp [alt, pow_mul]

/-- Adding the next term to an odd-length sum subtracts a positive weight. -/
private theorem alt_odd_step (k : ℕ) : alt (2 * k + 1 + 1) = alt (2 * k + 1) - midpointWeight (2 * k + 1) := by
  rw [alt, sum_range_succ]
  simp [alt, pow_succ, pow_mul, sub_eq_add_neg]

/-- Even partial sums of these decreasing weights increase. -/
private theorem alt_even_mono : Monotone (fun k ↦ alt (2 * k)) := by
  refine monotone_nat_of_le_succ (fun k ↦ ?_)
  change alt (2 * k) ≤ alt (2 * (k + 1))
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, alt_odd_step, alt_even_step]
  linarith [midpoint_weight_antitone (show 2 * k ≤ 2 * k + 1 by omega)]

/-- Odd partial sums of these decreasing weights decrease. -/
private theorem alt_odd_anti : Antitone (fun k ↦ alt (2 * k + 1)) := by
  refine antitone_nat_of_succ_le (fun k ↦ ?_)
  change alt (2 * (k + 1) + 1) ≤ alt (2 * k + 1)
  rw [alt_even_step, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, alt_odd_step]
  linarith [midpoint_weight_antitone (show 2 * k + 1 ≤ 2 * k + 1 + 1 by omega)]

/-- The first odd sum is precisely one. -/
private theorem alt_one : alt 1 = 1 := by
  simp [alt, midpointWeight]

/-- The second partial sum is one less the second weight. -/
private theorem alt_two : alt 2 = 1 - midpointWeight 1 := by
  have h := alt_odd_step 0
  simp only [mul_zero, zero_add, alt_one] at h
  exact h

/-- The two-level positive-sign alternating sum is strictly positive. -/
private theorem alt_two_pos : 0 < 1 - midpointWeight 1 := by
  rw [midpointWeight]
  have h : 1 < Real.sqrt ((1 : ℝ) + 1) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hd : 0 < Real.sqrt ((1 : ℝ) + 1) := zero_lt_one.trans h
  simpa using sub_pos.mpr ((inv_lt_one₀ hd).2 h)

/-- Every nonempty finite numerator is negative and bounded away from zero uniformly. -/
theorem midpoint_numerator_bounds (N : ℕ) (hN : 0 < N) :
    -1 ≤ midpointNumerator N ∧ midpointNumerator N ≤ -(1 - midpointWeight 1) ∧
      midpointNumerator N < 0 := by
  have odd_upper (k : ℕ) : alt (2 * k + 1) ≤ 1 := by
    simpa [alt_one] using (alt_odd_anti (Nat.zero_le k))
  have even_lower (k : ℕ) (hk : 1 ≤ k) : 1 - midpointWeight 1 ≤ alt (2 * k) := by
    simpa [alt_two] using (alt_even_mono hk)
  have even_odd (k : ℕ) : alt (2 * k) ≤ alt (2 * k + 1) := by
    rw [alt_even_step]
    linarith [midpoint_weight_pos (2 * k)]
  have hb : 1 - midpointWeight 1 ≤ alt N ∧ alt N ≤ 1 := by
    rcases Nat.even_or_odd' N with ⟨k, hk | hk⟩
    · rw [hk]
      exact ⟨even_lower k (by omega), (even_odd k).trans (odd_upper k)⟩
    · rw [hk]
      refine ⟨?_, odd_upper k⟩
      by_cases hz : k = 0
      · subst k
        simp only [mul_zero, zero_add, alt_one]
        linarith [midpoint_weight_pos 1]
      · exact (even_lower k (by omega)).trans (even_odd k)
  change -1 ≤ -alt N ∧ -alt N ≤ -(1 - midpointWeight 1) ∧ -alt N < 0
  exact ⟨neg_le_neg hb.2, neg_le_neg hb.1, neg_neg_of_pos (alt_two_pos.trans_le hb.1)⟩

/-- The finite partition function is at least the square root of the cutoff. -/
theorem sqrt_le_midpoint_partition (N : ℕ) :
    Real.sqrt (N : ℝ) ≤ midpointPartition N := by
  rcases N with _ | N
  · simp [midpointPartition]
  have hN : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsum : (∑ _n ∈ range (N + 1), (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) ≤ midpointPartition (N + 1) := by
    refine sum_le_sum (fun n hn ↦ inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_)
    exact Real.sqrt_le_sqrt (by exact_mod_cast (Nat.succ_le_of_lt (mem_range.1 hn)))
  have heq : ((N + 1 : ℕ) : ℝ) * (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ =
      Real.sqrt ((N + 1 : ℕ) : ℝ) := by
    rw [← div_eq_mul_inv, div_eq_iff hN.ne', ← sq, Real.sq_sqrt (by positivity)]
  simpa only [sum_const, card_range, nsmul_eq_mul, heq] using hsum

/-- The partition function is strictly positive for a physical, nonempty cutoff. -/
theorem midpoint_partition_pos (N : ℕ) (hN : 0 < N) : 0 < midpointPartition N :=
  (Real.sqrt_pos.2 (by exact_mod_cast hN)).trans_le (sqrt_le_midpoint_partition N)

/-- Scaling the normalized coherence by its finite partition function gives the actual numerator. -/
theorem midpoint_rescale (N : ℕ) (hN : 0 < N) :
    midpointPartition N * midpointCoherence N = midpointNumerator N := by
  rw [midpointCoherence, mul_comm, div_mul_cancel₀ _ (midpoint_partition_pos N hN).ne']

/-- Both the normalized coherence and the differently scaled Eq. (3) sequence have limits.
The first limit is zero and the second is strictly negative at this same point. -/
theorem midpoint_distinct_limits :
    Tendsto midpointCoherence atTop (𝓝 0) ∧
      ∃ A : ℝ, A < 0 ∧ Tendsto (fun N ↦ midpointPartition N * midpointCoherence N) atTop (𝓝 A) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp) hcast
  have hw : Tendsto midpointWeight atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hshift)
  obtain ⟨a, ha⟩ := midpoint_weight_antitone.tendsto_alternating_series_of_tendsto_zero hw
  have hap : 0 < a := by
    have hl := Antitone.alternating_series_le_tendsto ha midpoint_weight_antitone 1
    change alt 2 ≤ a at hl
    rw [alt_two] at hl
    exact alt_two_pos.trans_le hl
  have hS : Tendsto midpointNumerator atTop (𝓝 (-a)) := ha.neg
  have hZ : Tendsto midpointPartition atTop atTop :=
    tendsto_atTop_mono sqrt_le_midpoint_partition (Real.tendsto_sqrt_atTop.comp hcast)
  refine ⟨?_, -a, neg_neg_of_pos hap, ?_⟩
  · rw [show midpointCoherence = (fun N ↦ midpointNumerator N * (midpointPartition N)⁻¹) by
      funext N
      exact div_eq_mul_inv _ _]
    simpa only [mul_zero, Function.comp_apply] using hS.mul (tendsto_inv_atTop_zero.comp hZ)
  · exact hS.congr' ((eventually_ge_atTop 1).mono (fun N hN ↦ (midpoint_rescale N hN).symm))

/-- The physical coherence at this point is already nonzero at every nonempty finite cutoff. -/
theorem midpoint_coherence_neg (N : ℕ) (hN : 0 < N) : midpointCoherence N < 0 :=
  div_neg_of_neg_of_pos (midpoint_numerator_bounds N hN).2.2 (midpoint_partition_pos N hN)

end Qatlib.Papers.ZetaDqpt25.MainResults
