/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch96.MainResults.MultipleSolutions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Searching by ranges of the unknown multiplicity

Section 8.3(i) of [Grover1996] suggests testing ranges `k, …, 2k`. Here the
ranges run from dense to sparse. On `2^n` addresses, stage `j < n` corresponds
to `k = 2^(n - j - 1)`. The algorithm does not know the actual multiplicity.

The first stage samples a uniform address and checks it. Later stages sample a
Grover iteration count uniformly below `2 * 2^⌈j/2⌉` and check the output. The
trigonometric estimate of [BoyerEtAl1998] controls both the matching stage and
its predecessor. Together they give one-sided error at most one half in a
single pass through the ranges.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch96.MainResults

open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.UnknownCount
open Qatlib.Foundations.PureStateMath

/-- The number of addresses at the low end of the `j`-th multiplicity interval. -/
def bandStart (n j : ℕ) : ℕ := 2 ^ (n - (j + 1))

/-- A dyadic upper approximation to `√(2^j)`. -/
def bandScale (j : ℕ) : ℕ := 2 ^ ((j + 1) / 2)

/-- A stage samples the number of Grover iterations from the half-open interval
starting at zero and ending at this width. The final check is a separate query. -/
def bandWidth : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * bandScale (j + 1)

/-- Every band offers at least one trial length, including the initial direct check. -/
theorem bandWidth_pos (j : ℕ) : 0 < bandWidth j := by
  cases j <;> simp [bandWidth, bandScale]

private theorem band_factor (n j : ℕ) (hj : j < n) :
    2 ^ (j + 1) * bandStart n j = 2 ^ n := by
  rw [bandStart, ← pow_add, Nat.add_sub_of_le hj]

/-- With `n` positive, the `n` closed bands cover every possible nonzero count.
A power of two may belong to two consecutive bands. -/
theorem multiplicity_band_cover (n t : ℕ) (hn : 0 < n) (ht : 0 < t) (hle : t ≤ 2 ^ n) :
    ∃ j < n, bandStart n j ≤ t ∧ t ≤ 2 * bandStart n j := by
  have hex : ∃ j : ℕ, bandStart n j ≤ t := by
    refine ⟨n - 1, ?_⟩
    simpa [bandStart, Nat.sub_add_cancel hn] using (show 1 ≤ t from ht)
  let j := Nat.find hex
  have hj : j < n := by
    have hb : bandStart n (n - 1) ≤ t := by
      simpa [bandStart, Nat.sub_add_cancel hn] using (show 1 ≤ t from ht)
    have hmin : j ≤ n - 1 := Nat.find_min' hex hb
    omega
  refine ⟨j, hj, Nat.find_spec hex, ?_⟩
  by_cases hz : j = 0
  · rw [hz]
    rw [← band_factor n 0 hn] at hle
    norm_num at hle
    exact hle
  · have hprev : t < bandStart n (j - 1) :=
      lt_of_not_ge (Nat.find_min hex (show j - 1 < j by omega))
    have heq : bandStart n (j - 1) = 2 * bandStart n j := by
      unfold bandStart
      rw [show n - (j - 1 + 1) = n - (j + 1) + 1 by omega, pow_succ, mul_comm]
    exact hprev.le.trans_eq heq

private theorem bandScale_sq (j : ℕ) : 2 ^ j ≤ (bandScale j : ℝ) ^ 2 := by
  simp only [bandScale, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem bandScale_step (j : ℕ) : bandScale (j + 1) ≤ 2 * bandScale j := by
  rw [bandScale, bandScale, mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A multiplicity interval converts to a bound on the randomized-search threshold.
The initial band is treated separately since it contains the full set. -/
private theorem band_angle {n j t : ℕ} (hj : j < n) (hj0 : 0 < j)
    (hlo : bandStart n j ≤ t) (hhi : t ≤ 2 * bandStart n j)
    (θ : ℝ) (hd : Real.sin θ ^ 2 = (t : ℝ) / 2 ^ n)
    (hs : 0 < Real.sin (2 * θ)) :
    1 / Real.sin (2 * θ) ≤ (bandScale j : ℝ) := by
  have hfac := band_factor n j hj
  have hl : 2 ^ n ≤ 2 ^ (j + 1) * t := hfac.ge.trans (Nat.mul_le_mul_left _ hlo)
  have hu : 2 * t ≤ 2 ^ n := by
    rw [← hfac]
    calc
      _ ≤ 4 * bandStart n j := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 2 ≤ j + 1))
  have hNr : (0 : ℝ) < 2 ^ n := by positivity
  have hdensity : Real.sin θ ^ 2 ≤ 1 / 2 := by
    rw [hd, div_le_div_iff₀ hNr (by norm_num), one_mul, mul_comm]
    exact_mod_cast hu
  have hlower : 1 ≤ 2 * Real.sin θ ^ 2 * (2 : ℝ) ^ j := by
    have hr : (2 : ℝ) ^ n ≤ 2 ^ (j + 1) * t := by exact_mod_cast hl
    rw [hd]
    rw [pow_succ] at hr
    field_simp
    linarith
  have htrig : 2 * Real.sin θ ^ 2 ≤ Real.sin (2 * θ) ^ 2 := by
    rw [Real.sin_two_mul, mul_pow, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.cos θ ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ]) (sq_nonneg (Real.sin θ))]
  have hprod : 1 ≤ (Real.sin (2 * θ) * (bandScale j : ℝ)) ^ 2 := by
    rw [mul_pow]
    exact hlower.trans (mul_le_mul htrig (bandScale_sq j) (by positivity) (by positivity))
  rw [div_le_iff₀ hs, mul_comm]
  exact (sq_le_sq₀ (by norm_num) (by positivity)).mp (by simpa using hprod)

private theorem band_initial_failure {n : ℕ} (A : Finset (Reg n)) (ht : 0 < A.card) :
    CheckedFailure A 1 = 1 - (A.card : ℝ) / 2 ^ n := by
  rcases lt_or_eq_of_le (Finset.card_le_univ A) with hp | he
  · simpa only [card_reg, Nat.cast_pow, Nat.cast_ofNat] using
      (search_source_initial_trial (6 / 5) A ht hp).2.2.2
  · rw [(Finset.card_eq_iff_eq_univ A).mp he, (search_univ_failure Fintype.card_pos 1
      (by decide)).2, Finset.card_univ, card_reg, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity), sub_self]

private theorem doubled_window_failure {n : ℕ} (A : Finset (Reg n)) (θ : ℝ)
    (hd : Real.sin θ ^ 2 = (A.card : ℝ) / Fintype.card (Reg n))
    (hs : 0 < Real.sin (2 * θ)) (m : ℕ) (hm : 0 < m)
    (hsize : 2 * (1 / Real.sin (2 * θ)) ≤ m) :
    CheckedFailure A m ≤ 5 / 8 := by
  have h := search_checked_random_attempt Fintype.card_pos A m hm
  rw [h.2.1, h.1, (search_randomized_angle Fintype.card_pos A θ hd hs m hm).1]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 2 ≤ (m : ℝ) * Real.sin (2 * θ) := by
    rw [← mul_div_assoc] at hsize
    simpa using (div_le_iff₀ hs).mp hsize
  have ha : Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ)) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Real.sin_le_one (4 * m * θ)]
  linarith

private theorem band_reach_step {n : ℕ} (A : Finset (Reg n)) (j : ℕ) :
    RetryReach A bandWidth (j + 1) =
      RetryReach A bandWidth j * CheckedFailure A (bandWidth j) := by
  rw [RetryReach, RetryReach, Finset.prod_range_succ]

private theorem band_reach_le_failure {n : ℕ} (A : Finset (Reg n)) (j : ℕ) :
    RetryReach A bandWidth (j + 1) ≤ CheckedFailure A (bandWidth j) := by
  rw [band_reach_step]
  exact mul_le_of_le_one_left
    (search_checked_random_attempt Fintype.card_pos A _ (bandWidth_pos j)).2.2.1.2
    (search_retry_prefix Fintype.card_pos A bandWidth bandWidth_pos j).2.1

/-- If the true count falls in a later band, the matching stage fails with
probability at most `5/8` and its predecessor fails with probability at most `3/4`.
These bounds refer to checked outputs of randomized Grover circuits. -/
theorem consecutive_band_failures {n : ℕ} (A : Finset (Reg n)) (j : ℕ) (hj : j + 1 < n)
    (hlo : bandStart n (j + 1) ≤ A.card) (hhi : A.card ≤ 2 * bandStart n (j + 1)) :
    CheckedFailure A (bandWidth j) ≤ 3 / 4 ∧
    CheckedFailure A (bandWidth (j + 1)) ≤ 5 / 8 := by
  have hb : 0 < bandStart n (j + 1) := by unfold bandStart; positivity
  have ht := hb.trans_le hlo
  have hp : A.card < Fintype.card (Reg n) := by
    rw [card_reg, ← band_factor n (j + 1) hj]
    apply hhi.trans_lt
    have hpow : 1 < (2 : ℕ) ^ (j + 1) := one_lt_pow₀ (by decide) (by omega)
    exact Nat.mul_lt_mul_of_pos_right (by rw [pow_succ]; omega) hb
  obtain ⟨θ, _, _, hd, hs⟩ := search_principal_angle A ht hp
  have hth := band_angle hj (by omega) hlo hhi θ
    (by simpa only [card_reg, Nat.cast_pow, Nat.cast_ofNat] using hd) hs
  refine ⟨?_, doubled_window_failure A θ hd hs _ (bandWidth_pos (j + 1)) ?_⟩
  · cases j with
    | zero =>
      rw [bandWidth, band_initial_failure A ht]
      have hfac := band_factor n 1 hj
      have hcnt : 2 ^ n ≤ 4 * A.card := hfac.ge.trans (Nat.mul_le_mul_left _ hlo)
      have hq : 1 / 4 ≤ (A.card : ℝ) / 2 ^ n := by
        rw [le_div_iff₀ (by positivity)]
        have hc : (2 : ℝ) ^ n ≤ 4 * A.card := by exact_mod_cast hcnt
        linarith
      linarith
    | succ j =>
      have hsize : 1 / Real.sin (2 * θ) ≤ (bandWidth (j + 1) : ℝ) :=
        hth.trans (by exact_mod_cast bandScale_step (j + 1))
      have h := search_checked_random_attempt Fintype.card_pos A _ (bandWidth_pos (j + 1))
      rw [h.2.1, h.1]
      linarith [(search_randomized_angle Fintype.card_pos A θ hd hs _
        (bandWidth_pos (j + 1))).2.2 hsize]
  · rw [bandWidth, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hth (by norm_num)

/-- All nonzero counts are found with probability at least one half in at
most one trial per band. The empty set is rejected with certainty. -/
theorem band_pass_failure (n : ℕ) (hn : 0 < n) (A : Finset (Reg n)) :
    (A = ∅ → RetryReach A bandWidth n = 1) ∧
    (A.Nonempty → RetryReach A bandWidth n ≤ 1 / 2) := by
  refine ⟨fun he => by rw [he]; exact
    (search_empty_live Fintype.card_pos bandWidth bandWidth_pos n).1, ?_⟩
  intro ha
  have ht := Finset.card_pos.mpr ha
  obtain ⟨j, hj, hlo, hhi⟩ := multiplicity_band_cover n A.card hn ht
    (by rw [← card_reg n]; exact Finset.card_le_univ A)
  apply (search_retry_reach_mono Fintype.card_pos A bandWidth bandWidth_pos (j+1) n hj).trans
  cases j with
  | zero =>
    apply (band_reach_le_failure A 0).trans
    rw [bandWidth, band_initial_failure A ht]
    have hcnt : 2 ^ n ≤ 2 * A.card :=
      (band_factor n 0 hj).ge.trans (Nat.mul_le_mul_left _ hlo)
    have hq : 1 / 2 ≤ (A.card : ℝ) / 2 ^ n := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hc : (2 : ℝ) ^ n ≤ 2 * A.card := by exact_mod_cast hcnt
      linarith
    linarith
  | succ j =>
    obtain ⟨hprev, hcurr⟩ := consecutive_band_failures A j hj hlo hhi
    rw [band_reach_step]
    exact (mul_le_mul ((band_reach_le_failure A j).trans hprev) hcurr
      (search_checked_random_attempt Fintype.card_pos A _ (bandWidth_pos (j+1))).2.2.1.2
      (by norm_num)).trans (by norm_num)

end Qatlib.Papers.GroverSearch96.MainResults
