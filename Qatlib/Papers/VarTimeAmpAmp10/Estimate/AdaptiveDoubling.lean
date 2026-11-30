/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VarTimeAmpAmp10.AmplEstimateC
public import Mathlib.Data.List.GetD

/-!
# Adaptive doubling for stopped-mass estimation

[Ambainis2012], Theorem 4, uses an estimate that may finish sooner when
the stopped mass is larger. The test below compares the measured
amplitude with the current resolution, so it needs no knowledge of the
true mass. A good median is sound when it passes the test, and a
sufficient resolution guarantees that a good median passes. Each
round uses a fresh product law of the counted estimation circuit.

See [the preprint](https://arxiv.org/abs/1010.4458).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.VarTimeAmpAmp10.Estimate

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.CircuitLang.XorOracle
open Qatlib.Papers.VarTimeAmpAmp10.AmplEstimate
open Qatlib.Papers.VarTimeAmpAmp10.AmplEstimateC
open Qatlib.Papers.VarTimeAmpAmp10.AmplCascade
open Qatlib.Papers.VarTimeAmpAmp10.CoherentStop
open Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm
open scoped Matrix

/-- The dyadic schedule starts with the smallest supported resolution. -/
def doublingResolution (i : ℕ) : ℕ := 2 ^ (i + 1)

/-- All rounds have at least two counter outcomes. -/
theorem doublingResolution_two (i : ℕ) : 2 ≤ doublingResolution i := by
  unfold doublingResolution
  rw [pow_succ]
  have h : 1 ≤ (2 : ℕ) ^ i := Nat.one_le_pow i 2 (by decide)
  omega

/-- A certified error bound for the square root of the measured mass. -/
def amplitudeRadius (M : ℕ) : ℝ := 3 * Real.pi / (M : ℝ)

/-- The estimator accepts when the measured amplitude is large enough
relative to the current resolution and requested relative error. -/
def adaptiveAccept (c : ℝ) (M : ℕ) (estimate : ℝ) : Prop :=
  3 * amplitudeRadius M ≤ c * Real.sqrt estimate

/-- A condition on the true mass used to analyze the test. -/
def adaptiveReady (c : ℝ) (M : ℕ) (mass : ℝ) : Prop :=
  (3 + c) * amplitudeRadius M ≤ c * Real.sqrt mass

/-- The mass-dependent BHMT radius implies an absolute bound in
amplitude units, uniformly for all masses in the probability interval. -/
theorem abs_sqrt_sub_le_amplitudeRadius {a e : ℝ} (ha : 0 ≤ a)
    (he : 0 ≤ e) {M : ℕ} (hM : 2 ≤ M) (hgood : |e - a| ≤ bhmtRadius a M) :
    |Real.sqrt e - Real.sqrt a| ≤ amplitudeRadius M := by
  let s := Real.sqrt a
  let z := Real.sqrt e
  let q := Real.pi / (M : ℝ)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hq : 0 < q := div_pos Real.pi_pos hM'
  have hs : 0 ≤ s := Real.sqrt_nonneg a
  have hz : 0 ≤ z := Real.sqrt_nonneg e
  have hroot : Real.sqrt (a * (1 - a)) ≤ s :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have hscale : bhmtRadius a M ≤ 2 * q * s + q ^ 2 := by
    unfold bhmtRadius
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * Real.pi by positivity)
    have h' := div_le_div_of_nonneg_right h hM'.le
    dsimp [q]
    rw [div_pow]
    linarith only [h', show 2 * Real.pi * s / (M : ℝ) = 2 * (Real.pi / M) * s by ring]
  have habs : |z ^ 2 - s ^ 2| ≤ 2 * q * s + q ^ 2 := by
    simpa only [z, s, Real.sq_sqrt he, Real.sq_sqrt ha] using hgood.trans hscale
  have hzupper : z ≤ s + q := by
    apply (sq_le_sq₀ hz (add_nonneg hs hq.le)).mp
    nlinarith only [(abs_le.mp habs).2]
  have hzlower : s - z ≤ 3 * q := by
    by_cases hsq : s ≤ q
    · linarith
    by_cases hzs : s ≤ z
    · linarith
    have hqprod : q ^ 2 ≤ q * s := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (le_of_not_ge hsq) hq.le
    have hdiff : 0 ≤ s - z := sub_nonneg.mpr (le_of_not_ge hzs)
    have hmul : s * (s - z) ≤ s ^ 2 - z ^ 2 := by
      nlinarith only [mul_nonneg hz hdiff]
    have hb : s * (s - z) ≤ s * (3 * q) := by
      nlinarith only [hmul, (abs_le.mp habs).1, hqprod]
    exact (mul_le_mul_iff_right₀ (hq.trans (lt_of_not_ge hsq))).mp
      (by simpa only [mul_comm s] using hb)
  have hfinal : |z - s| ≤ 3 * q := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [z, s, q, amplitudeRadius, mul_div_assoc] using hfinal

/-- Whenever a good median passes the data-dependent test, its relative
mass error is at most `c` times the returned estimate. -/
theorem adaptive_accept_relative {a e c : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hc1 : c ≤ 1) {M : ℕ} (hM : 2 ≤ M)
    (hgood : |e - a| ≤ bhmtRadius a M) (haccept : adaptiveAccept c M e) :
    |a - e| ≤ c * e := by
  let s := Real.sqrt a
  let z := Real.sqrt e
  let B := amplitudeRadius M
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hB : 0 ≤ B := by dsimp [B, amplitudeRadius]; positivity
  have haccept' : 3 * B ≤ c * z := haccept
  have hBz : B ≤ z := by linarith [mul_le_mul_of_nonneg_right hc1 hz]
  have hdist : |s - z| ≤ B := by
    rw [abs_sub_comm]
    exact abs_sqrt_sub_le_amplitudeRadius ha he hM hgood
  have hsum : s + z ≤ 3 * z := by linarith [(abs_le.mp hdist).2]
  calc
    |a - e| = |s - z| * (s + z) := by
      rw [← Real.sq_sqrt ha, ← Real.sq_sqrt he]
      change |s ^ 2 - z ^ 2| = _
      rw [show s ^ 2 - z ^ 2 = (s - z) * (s + z) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hs hz)]
    _ ≤ B * (3 * z) := mul_le_mul hdist hsum (add_nonneg hs hz) hB
    _ ≤ c * e := by
      have hb := mul_le_mul_of_nonneg_right haccept' hz
      rw [← Real.sq_sqrt he]
      change _ ≤ c * z ^ 2
      nlinarith only [hb]

/-- After the true amplitude reaches the ready scale, every good median
passes the same data-dependent test. -/
theorem adaptive_ready_accept {a e c : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hc : 0 < c)
    {M : ℕ} (hM : 2 ≤ M) (hgood : |e - a| ≤ bhmtRadius a M)
    (hready : adaptiveReady c M a) : adaptiveAccept c M e := by
  have h := (abs_le.mp (abs_sqrt_sub_le_amplitudeRadius ha he hM hgood)).1
  have hd := mul_le_mul_of_nonneg_left h hc.le
  unfold adaptiveReady at hready
  unfold adaptiveAccept
  nlinarith only [hd, hready]

/-- Each decoded median is nonnegative because the sorted record
consists entirely of squared sines. -/
theorem adaptive_median_nonneg (M r : ℕ) (record : Fin (2 * r + 1) → Fin M) :
    0 ≤ estimatedWeight M r record := by
  unfold estimatedWeight vtMedianEstimate sortedBlockMedian
  let src := List.ofFn (fun i => aeEstimate M (record i))
  let sorted := (insertionSortCounted src).1
  have hlen : sorted.length = 2 * r + 1 := by
    rw [show sorted = (insertionSortCounted src).1 from rfl, insertionSortCounted_length]
    exact List.length_ofFn
  have hi : r < sorted.length := by omega
  change 0 ≤ sorted.getD r 0
  rw [List.getD_eq_getElem _ _ hi]
  have hm : sorted[r] ∈ src :=
    (insertionSortCounted_perm src).mem_iff.mp (List.getElem_mem hi)
  obtain ⟨i, hi'⟩ := List.mem_ofFn.mp hm
  rw [← hi']
  exact sq_nonneg _

/-- The continuation probability of the actual fresh estimator at a
given dyadic resolution. A returned median passes if it satisfies
`adaptiveAccept`, independently of the true mass parameter. -/
def adaptiveContinueChance {a w : ℕ} (c : ℝ) (r i : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) : ℝ := by
  classical
  exact (aeLaw (doublingResolution i) A j (stopFinset f) hA (doublingResolution_two i)).probEvent
    (fun record : Fin (2 * r + 1) → Fin (doublingResolution i) =>
      ¬adaptiveAccept c (doublingResolution i) (estimatedWeight (doublingResolution i) r record))

/-- The continuation probability lies in the probability interval. -/
theorem adaptive_continue_chance_mem_Icc {a w : ℕ} (c : ℝ) (r i : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) :
    adaptiveContinueChance c r i A hA j f ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold adaptiveContinueChance FinDist.probEvent
  let p := aeLaw (doublingResolution i) A j (stopFinset f) hA (doublingResolution_two i)
  have hnn (record : Fin (2 * r + 1) → Fin (doublingResolution i)) : 0 ≤ p.probOf record :=
    Finset.prod_nonneg fun k _ => p.nonneg (record k)
  refine ⟨Finset.sum_nonneg (fun record _ => hnn record), ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun record _ _ => hnn record)).trans_eq (p.sum_probOf _)

/-- Beyond the ready scale the continuation probability of a fresh
round is bounded by its actual median failure probability. -/
theorem adaptive_continue_chance_le {a w : ℕ} (c : ℝ) (r i : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (hc : 0 < c)
    (hready : adaptiveReady c (doublingResolution i)
      (MeasureProb (preparedAAState A j) (stopFinset f))) :
    adaptiveContinueChance c r i A hA j f ≤ (8 / 9 : ℝ) ^ r := by
  classical
  let M := doublingResolution i
  have hM : 2 ≤ M := doublingResolution_two i
  let a₀ := MeasureProb (preparedAAState A j) (stopFinset f)
  let p := aeLaw M A j (stopFinset f) hA hM
  have ha : 0 ≤ a₀ := measureProb_nonneg _ _
  have hfail := median_abs_failure M hM r A hA j f
  refine le_trans ?_ hfail
  unfold adaptiveContinueChance FinDist.probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro record hrecord
    have hcont := (Finset.mem_filter.mp hrecord).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge ?_⟩
    intro hgood
    exact hcont (adaptive_ready_accept ha (adaptive_median_nonneg M r record) hc hM hgood hready)
  · intro record _ _
    exact Finset.prod_nonneg (fun k _ => p.nonneg (record k))

/-- Increasing resolution preserves readiness for a fixed positive
relative accuracy parameter. -/
theorem adaptive_ready_mono {c a : ℝ} {M N : ℕ}
    (hc : 0 < c) (hM : 2 ≤ M) (hMN : M ≤ N) (h : adaptiveReady c M a) :
    adaptiveReady c N a := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hb : amplitudeRadius N ≤ amplitudeRadius M :=
    div_le_div_of_nonneg_left (by positivity) hM' hMN'
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans h

/-- Zero stopped mass always produces a median of zero on the support of
the circuit law, so the adaptive test can only continue to its cap. -/
theorem adaptive_continue_chance_eq_one_of_zero {a w : ℕ} (c : ℝ) (r i : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool)
    (hz : MeasureProb (preparedAAState A j) (stopFinset f) = 0) :
    adaptiveContinueChance c r i A hA j f = 1 := by
  classical
  let M := doublingResolution i
  have hM : 2 ≤ M := doublingResolution_two i
  let p := aeLaw M A j (stopFinset f) hA hM
  unfold adaptiveContinueChance FinDist.probEvent
  rw [Finset.sum_subset (Finset.filter_subset _ _)]
  · exact p.sum_probOf _
  · intro record _ hrecord
    apply le_antisymm _ (Finset.prod_nonneg fun k _ => p.nonneg (record k))
    apply le_of_not_gt
    intro hp
    have hzero := estimatedWeight_zero_support M hM r A hA j f hz record hp
    apply hrecord
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [adaptiveAccept, hzero, Real.sqrt_zero, mul_zero]
    apply not_le_of_gt
    have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    unfold amplitudeRadius
    positivity

/-- The first measured record that passes the test before the cap. The
unreached records may be regarded as potential fresh samples. -/
def adaptiveStopIndex (c : ℝ) (r N : ℕ)
    (records : (i : ℕ) → Fin (2 * r + 1) → Fin (doublingResolution i)) : Option ℕ := by
  classical
  exact if h : ∃ i < N, adaptiveAccept c (doublingResolution i)
      (estimatedWeight (doublingResolution i) r (records i))
    then some (Nat.find h) else none

/-- The returned index passes the test and no earlier round passed it. -/
theorem adaptive_stop_index_spec (c : ℝ) (r N : ℕ)
    (records : (i : ℕ) → Fin (2 * r + 1) → Fin (doublingResolution i))
    {i : ℕ} (hi : adaptiveStopIndex c r N records = some i) :
    i < N ∧ adaptiveAccept c (doublingResolution i)
      (estimatedWeight (doublingResolution i) r (records i)) ∧
      ∀ j < i, ¬adaptiveAccept c (doublingResolution j)
        (estimatedWeight (doublingResolution j) r (records j)) := by
  classical
  unfold adaptiveStopIndex at hi
  split at hi
  next h =>
    have hfind := Option.some.inj hi
    have hs := Nat.find_spec h
    rw [hfind] at hs
    refine ⟨hs.1, hs.2, ?_⟩
    intro j hj ha
    exact (Nat.find_min h (by omega)) ⟨hj.trans hs.1, ha⟩
  next _ => contradiction

/-- The reciprocal-amplitude resolution scale sufficient for readiness. -/
def adaptiveReadyScale (c a : ℝ) : ℝ := (3 * Real.pi * (3 + c)) / (c * Real.sqrt a)

/-- The ready test is equivalent to exceeding the analysis scale. -/
theorem adaptive_ready_iff_scale_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {M : ℕ} (hM : 2 ≤ M) : adaptiveReady c M a ↔ adaptiveReadyScale c a ≤ M := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hp : 0 < c * Real.sqrt a := mul_pos hc (Real.sqrt_pos.mpr ha)
  unfold adaptiveReady adaptiveReadyScale amplitudeRadius
  rw [show (3 + c) * (3 * Real.pi / (M : ℝ)) =
    (3 * Real.pi * (3 + c)) / (M : ℝ) by ring,
    div_le_iff₀ hM', div_le_iff₀ hp, mul_comm (M : ℝ)]

/-- At positive mass the first ready resolution is at most twice the
reciprocal-amplitude scale, with a minimum initial resolution of two. -/
theorem exists_adaptive_ready_resolution {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∃ J, adaptiveReady c (doublingResolution J) a ∧
      (doublingResolution J : ℝ) ≤ max 2 (2 * adaptiveReadyScale c a) ∧
      ∀ i < J, ¬adaptiveReady c (doublingResolution i) a := by
  classical
  let B := adaptiveReadyScale c a
  obtain ⟨n, hn⟩ := exists_nat_ge B
  have hnle : (n : ℝ) ≤ doublingResolution n := by
    exact_mod_cast (show n ≤ doublingResolution n by
      unfold doublingResolution
      have h : n + 1 < (2 : ℕ) ^ (n + 1) := Nat.lt_two_pow_self
      omega)
  have hx : ∃ J : ℕ, B ≤ (doublingResolution J : ℝ) := ⟨n, hn.trans hnle⟩
  refine ⟨Nat.find hx,
    (adaptive_ready_iff_scale_le hc ha (doublingResolution_two _)).mpr (Nat.find_spec hx),
      ?_, ?_⟩
  swap
  · intro i hi hready
    exact Nat.find_min hx hi ((adaptive_ready_iff_scale_le hc ha (doublingResolution_two i)).mp hready)
  cases hJ : Nat.find hx with
  | zero => exact le_max_left _ _
  | succ m =>
    have hm : (doublingResolution m : ℝ) < B :=
      lt_of_not_ge (Nat.find_min hx (by omega))
    have hrec : (doublingResolution (m + 1) : ℝ) = 2 * (doublingResolution m : ℝ) := by
      simp only [doublingResolution, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ _ (m + 1), mul_comm]
    rw [hrec]
    exact (mul_le_mul_of_nonneg_left hm.le (by norm_num)).trans (le_max_right _ _)

end Qatlib.Papers.VarTimeAmpAmp10.Estimate
