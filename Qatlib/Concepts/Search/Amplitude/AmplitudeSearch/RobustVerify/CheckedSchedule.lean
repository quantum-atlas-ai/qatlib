/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.RobustVerify.PhaseHybrid
public import Mathlib.Data.Nat.Sqrt
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.SearchRandomized
import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.InterruptMin.SearchBoundary
import Qatlib.Concepts.Search.Amplitude.SearchStopping.UnknownCount.SearchSchedule
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Witness-checked Grover search with bounded-error tests

Diffusion acts on the candidate register and leaves the record register untouched.
The random iteration window depends only on the number of candidates. A separate exact
witness check is applied to a measured candidate. The cost ledger uses checker invocations
as its units and counts preparation and its inverse separately.

[Variable time search, bounded-error extension](https://arxiv.org/abs/2302.06749v3)
and [Triangle finding, Section 2](https://arxiv.org/abs/1407.0085v2) motivate the construction.
-/

open scoped BigOperators
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.SearchStopping.UnknownCount

namespace Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {I Ω W : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

/-- Extend candidate diffusion to the workspace, using the same diffusion in each record slice. -/
noncomputable def diffuse (v : SearchSpace I Ω) : SearchSpace I Ω :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun y =>
    ApplyGate (Diffusion I) (fun x => v x y) i

/-- The extension of unitary diffusion preserves squared Euclidean norm. -/
theorem diffuse_norm_sq (hI : 0 < Fintype.card I) (v : SearchSpace I Ω) :
    ‖diffuse v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, diffuse]
  rw [Finset.sum_comm (f := fun i y => ‖ApplyGate (Diffusion I) (fun x => v x y) i‖ ^ 2),
    Finset.sum_comm (f := fun i y => ‖v i y‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro y _
  simpa only [Complex.normSq_eq_norm_sq, ApplyGate] using
    sum_normSq_mulVec_of_mem_unitaryGroup (diffusion_unitary hI) (fun i => v i y)

omit [Fintype Ω] in
/-- Diffusion acts linearly on differences in the joint workspace. -/
theorem diffuse_sub (v w : SearchSpace I Ω) : diffuse (v - w) = diffuse v - diffuse w := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro y
  change (Diffusion I).mulVec (fun x => v x y - w x y) i =
    (Diffusion I).mulVec (fun x => v x y) i - (Diffusion I).mulVec (fun x => w x y) i
  exact congrFun (Matrix.mulVec_sub (Diffusion I) (fun x => v x y) (fun x => w x y)) i

/-- Candidate diffusion extended by the identity on the workspace is an isometry. -/
theorem diffuse_isometry (hI : 0 < Fintype.card I) :
    Isometry (diffuse : SearchSpace I Ω → SearchSpace I Ω) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← diffuse_sub]
  have hs := diffuse_norm_sq hI (x - y)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs

/-- A clean ideal Grover iterate is the ordinary candidate state with a fixed workspace seed. -/
noncomputable def cleanIterate (A : Finset I) (seed : EuclideanSpace ℂ Ω) (j : ℕ) :
    SearchSpace I Ω :=
  withSeed seed (WithLp.toLp 2 (SearchState A j))

/-- The exact phase followed by diffusion advances the Public Grover state by one iterate. -/
theorem clean_iterate_succ (A : Finset I) (seed : EuclideanSpace ℂ Ω) (j : ℕ) :
    diffuse (idealPhase (fun i => decide (i ∈ A)) (cleanIterate A seed j)) =
      cleanIterate A seed (j + 1) := by
  have hr (C : Circuit I) (n : ℕ) : RepeatCircuit C (n + 1) = RepeatCircuit C n ++ C := by
    induction n with
    | zero => simp [RepeatCircuit]
    | succ n ih =>
      calc
        _ = C ++ RepeatCircuit C (n + 1) := rfl
        _ = C ++ (RepeatCircuit C n ++ C) := by rw [ih]
        _ = RepeatCircuit C (n + 1) ++ C := by rw [← List.append_assoc]; rfl
  have hstep : SearchState A (j + 1) =
      ApplyGate (Diffusion I) (ApplyGate (SetOracle A) (SearchState A j)) := by
    unfold SearchState GroverState GroverCircuit
    rw [hr, run_append]
    rfl
  ext i y
  simp only [cleanIterate, diffuse, withSeed, idealPhase, controlled,
    LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hstep]
  have horacle (x : I) :
      (if decide (x ∈ A) then LinearIsometryEquiv.neg ℂ
        else LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Ω))
          (SearchState A j x • seed) y =
      ApplyGate (SetOracle A) (SearchState A j) x * seed y := by
    rw [SetOracle, applyGate_phaseOracle]
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [horacle]
  change (∑ x, Diffusion I i x * (ApplyGate (SetOracle A) (SearchState A j) x * seed y)) =
    (∑ x, Diffusion I i x * ApplyGate (SetOracle A) (SearchState A j) x) * seed y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Grover evolution using reversible approximate phase queries. -/
noncomputable def noisyIterate (seed : EuclideanSpace ℂ Ω)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool) (j : ℕ) :
    SearchSpace I Ω :=
  evolve (fun _ v => diffuse (checkedPhase U read v)) (withSeed seed (WithLp.toLp 2 (Uniform I))) j

/-- Every ideal iterate with a unit seed has unit Euclidean norm. -/
theorem clean_iterate_norm (hI : 0 < Fintype.card I) (A : Finset I)
    (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1) (j : ℕ) :
    ‖cleanIterate A seed j‖ = 1 := by
  rw [cleanIterate, with_seed_norm seed hs]
  have h : ‖(WithLp.toLp 2 (SearchState A j) : EuclideanSpace ℂ I)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact normalized_groverState hI A j
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [one_pow] using h)

/-- Every approximate iterate is normalized, including components that leak out of the
initialized workspace. -/
theorem noisy_iterate_norm (hI : 0 < Fintype.card I)
    (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool) (j : ℕ) :
    ‖noisyIterate seed U read j‖ = 1 := by
  induction j with
  | zero => exact clean_iterate_norm hI ∅ seed hs 0
  | succ j ih =>
    have hd := diffuse_norm_sq hI (checkedPhase U read (noisyIterate seed U read j))
    rw [(checkedPhase U read).norm_map, ih] at hd
    change ‖diffuse (checkedPhase U read (noisyIterate seed U read j))‖ = 1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hd

/-- The approximate Grover trajectory is at Euclidean distance at most 2j√δ from the
exact trajectory when each prepared record has error at most δ. -/
theorem noisy_iterate_dist_le (hI : 0 < Fintype.card I) (A : Finset I)
    (seed : EuclideanSpace ℂ Ω)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (herr : ∀ i, ∑ y, (if read y ≠ decide (i ∈ A) then ‖U i seed y‖ ^ 2 else 0) ≤ δ)
    (j : ℕ) :
    dist (noisyIterate seed U read j) (cleanIterate A seed j) ≤ (j : ℝ) * (2 * √δ) := by
  refine evolve_dist_le (fun _ v => diffuse (checkedPhase U read v)) (cleanIterate A seed)
    (2 * √δ) ?_ ?_ j
  · intro _
    exact (diffuse_isometry hI).comp (checkedPhase U read).isometry
  · intro k
    rw [← clean_iterate_succ A seed k, (diffuse_isometry hI).dist_eq, dist_eq_norm]
    have hn : ‖(WithLp.toLp 2 (SearchState A k) : EuclideanSpace ℂ I)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact normalized_groverState hI A k
    have hs := checked_phase_error_sq U read (fun i => decide (i ∈ A)) seed δ herr
      (WithLp.toLp 2 (SearchState A k))
    rw [hn, mul_one] at hs
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hδ]
    simpa only [cleanIterate, show (2 : ℝ) ^ 2 = 4 by norm_num] using hs

/-- Project the measured candidate to a finite acceptance set, preserving its record state. -/
noncomputable def keepCandidates (A : Finset I) (v : SearchSpace I Ω) : SearchSpace I Ω :=
  WithLp.toLp 2 fun i => if i ∈ A then v i else 0

/-- The success probability is the squared norm of the selected candidate blocks. -/
noncomputable def acceptedMass (A : Finset I) (v : SearchSpace I Ω) : ℝ :=
  ‖keepCandidates A v‖ ^ 2

/-- The candidate event probability is the sum of the corresponding Born block probabilities. -/
theorem accepted_mass_eq (A : Finset I) (v : SearchSpace I Ω) :
    acceptedMass A v = ∑ i ∈ A, ‖v i‖ ^ 2 := by
  unfold acceptedMass
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ = ∑ i, (if i ∈ A then ‖v i‖ ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [keepCandidates, hi]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- The zero-iteration clean search law and every later clean iterate agree with the ordinary
Grover candidate law after marginalizing the workspace. -/
theorem accepted_mass_clean (A : Finset I) (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1)
    (j : ℕ) : acceptedMass A (cleanIterate A seed j) = MeasureProb (SearchState A j) A := by
  rw [accepted_mass_eq]
  simp [MeasureProb, BornProb, cleanIterate, withSeed, norm_smul, hs]

/-- The norm of a selected candidate difference is bounded by the norm before selection. -/
theorem keep_candidates_dist_le (A : Finset I) (x y : SearchSpace I Ω) :
    dist (keepCandidates A x) (keepCandidates A y) ≤ dist x y := by
  have heq : keepCandidates A x - keepCandidates A y = keepCandidates A (x - y) := by
    ext i z
    by_cases hi : i ∈ A <;> simp [keepCandidates, hi]
  rw [dist_eq_norm, dist_eq_norm, heq]
  have hsq := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ A) (f := fun i => ‖(x - y) i‖ ^ 2) (fun _ _ _ => sq_nonneg _)
  rw [← accepted_mass_eq, ← PiLp.norm_sq_eq_of_L2] at hsq
  unfold acceptedMass at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The square-root success probabilities of two states differ by at most their Euclidean
distance. -/
theorem accepted_mass_sqrt_dist (A : Finset I) (x y : SearchSpace I Ω) :
    |√(acceptedMass A x) - √(acceptedMass A y)| ≤ dist x y := by
  unfold acceptedMass
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact (show _ ≤ dist (keepCandidates A x) (keepCandidates A y) from
    by simpa [dist_eq_norm] using
      (abs_norm_sub_norm_le (keepCandidates A x) (keepCandidates A y))).trans
        (keep_candidates_dist_le A x y)

/-- Measurement followed by exact checking changes the success probability by at most twice
the Euclidean distance between unit states. -/
theorem accepted_mass_sub_le (A : Finset I) (x y : SearchSpace I Ω)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    acceptedMass A y - acceptedMass A x ≤ 2 * dist x y := by
  have hk (z : SearchSpace I Ω) : ‖keepCandidates A z‖ ≤ ‖z‖ := by
    have hz : keepCandidates A (0 : SearchSpace I Ω) = 0 := by
      apply PiLp.ext
      intro i
      simp [keepCandidates]
    simpa [hz] using keep_candidates_dist_le A z 0
  have hs := (hk x).trans hx.le
  have ht := (hk y).trans hy.le
  have hd : ‖keepCandidates A y‖ - ‖keepCandidates A x‖ ≤ dist x y := by
    simpa [abs_sub_comm] using
      (le_abs_self (‖keepCandidates A y‖ - ‖keepCandidates A x‖)).trans
        ((show _ ≤ dist (keepCandidates A y) (keepCandidates A x) from
         by simpa [dist_eq_norm] using
          abs_norm_sub_norm_le (keepCandidates A y) (keepCandidates A x)).trans
            ((keep_candidates_dist_le A y x).trans_eq (dist_comm y x)))
  unfold acceptedMass
  calc
    _ = (‖keepCandidates A y‖ - ‖keepCandidates A x‖) *
        (‖keepCandidates A y‖ + ‖keepCandidates A x‖) := by ring
    _ ≤ dist x y * (‖keepCandidates A y‖ + ‖keepCandidates A x‖) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ dist x y * 2 := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ = _ := mul_comm _ _

/-- Use one more than the integer square root of the candidate count as the iteration width. -/
def searchWidth (n : ℕ) : ℕ := n.sqrt + 1

/-- The schedule has a nonempty sampling window. -/
theorem search_width_pos (n : ℕ) : 0 < searchWidth n :=
  Nat.zero_lt_succ _

/-- The integer window reaches the search threshold with at most one unit of slack. -/
theorem search_width_bounds (n : ℕ) :
    Real.sqrt n ≤ (searchWidth n : ℝ) ∧ (searchWidth n : ℝ) ≤ Real.sqrt n + 1 := by
  simp only [searchWidth, Nat.cast_add, Nat.cast_one]
  constructor
  · apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  · apply add_le_add_left
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' n

/-- Every nonempty marked set has ideal mean success at least one quarter in the
candidate-count window, including the endpoint where all candidates are marked. -/
theorem randomized_success_search_width (A : Finset I) (hA : A.Nonempty) :
    (1 : ℝ) / 4 ≤ RandomizedSuccess A (searchWidth (Fintype.card I)) := by
  have hpos := Finset.card_pos.mpr hA
  have hI := hpos.trans_le (Finset.card_le_univ A)
  have hm := search_width_pos (Fintype.card I)
  by_cases ha : A.card < Fintype.card I
  · obtain ⟨θ, hθ, hθπ, hs, hdouble⟩ := search_principal_angle A hpos ha
    apply (search_randomized_angle hI A θ hs hdouble _ hm).2.2
    exact (search_integer_cap _ _ hpos ha θ hθ hθπ hs).2.trans (search_width_bounds _).1
  · have heq : A = Finset.univ := (Finset.card_eq_iff_eq_univ A).mp
      (le_antisymm (Finset.card_le_univ A) (le_of_not_gt ha))
    rw [heq, Qatlib.Concepts.AmplitudeSearch.InterruptMin.search_randomized_univ hI _ hm]
    norm_num

/-- Mean verified success for a fresh attempt with a uniformly sampled iteration count. -/
noncomputable def meanAcceptedMass (A : Finset I) (seed : EuclideanSpace ℂ Ω)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool) : ℝ :=
  let m := searchWidth (Fintype.card I)
  (∑ j ∈ Finset.range m, acceptedMass A (noisyIterate seed U read j)) / (m : ℝ)

/-- A sufficiently accurate coherent phase yields constant verified success for every nonempty
marked set. The error budget and the iteration window are independent of the marked count. -/
theorem mean_accepted_mass_ge (A : Finset I) (hA : A.Nonempty)
    (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (herr : ∀ i, ∑ y, (if read y ≠ decide (i ∈ A) then ‖U i seed y‖ ^ 2 else 0) ≤ δ)
    (hbudget : 4 * (searchWidth (Fintype.card I) : ℝ) * √δ ≤ 1 / 8) :
    (1 : ℝ) / 8 ≤ meanAcceptedMass A seed U read := by
  let m := searchWidth (Fintype.card I)
  have hm : (0 : ℝ) < m := by exact_mod_cast search_width_pos (Fintype.card I)
  have hI := (Finset.card_pos.mpr hA).trans_le (Finset.card_le_univ A)
  have hpoint (j : ℕ) (hj : j ∈ Finset.range m) :
      MeasureProb (SearchState A j) A ≤ acceptedMass A (noisyIterate seed U read j) + 1/8 := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hdist := noisy_iterate_dist_le hI A seed U read δ hδ herr j
    have hprob := accepted_mass_sub_le A _ _
      (noisy_iterate_norm hI seed hs U read j) (clean_iterate_norm hI A seed hs j)
    rw [accepted_mass_clean A seed hs j] at hprob
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (Real.sqrt_nonneg δ)]
  have hb := randomized_success_search_width A hA
  unfold RandomizedSuccess at hb
  change _ ≤ (∑ j ∈ Finset.range m, _) / (m : ℝ) at hb ⊢
  apply (le_div_iff₀ hm).2
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith [(le_div_iff₀ hm).1 hb]

/-- For amplitude accuracy at window width m, use a number of repetition pairs
linear in the binary logarithm of m. -/
def majorityPairs (m : ℕ) : ℕ := 6 * (2 * (Nat.log2 m + 1) + 10)

/-- The logarithmic repetition budget makes the coherent success loss at most one eighth. -/
theorem majority_pairs_accuracy (m : ℕ) :
    4 * (m : ℝ) * √((2 : ℝ) / 3 * (8 / 9) ^ majorityPairs m) ≤ 1 / 8 := by
  let k := Nat.log2 m + 1
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ k := by
    dsimp [k]
    rw [Nat.log2_eq_log_two]
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (x := m) (by decide)).le
  have hp : (8 / 9 : ℝ) ^ majorityPairs m ≤ (1 / 2 : ℝ) ^ (2 * k + 10) := by
    change (8 / 9 : ℝ) ^ (6 * (2 * k + 10)) ≤ _
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hs : √((2 : ℝ) / 3 * (8 / 9) ^ majorityPairs m) ≤ (1 / 2 : ℝ) ^ k / 32 := by
    apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      _ ≤ (1 / 2 : ℝ) ^ (2 * k + 10) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) (majorityPairs m)]
      _ = ((1 / 2 : ℝ) ^ k / 32) ^ 2 := by rw [pow_add, mul_comm 2 k, pow_mul]; ring
  calc
    _ ≤ 4 * (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k / 32) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hs
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      have he : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      linarith [show 4 * (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k / 32) =
        ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) / 8 by ring]

/-- Fresh odd majority and the candidate-count schedule give constant verified success
from one-third-error reversible tests with explicit logarithmic repetition count. -/
theorem mean_accepted_mass_majority (A : Finset I) (hA : A.Nonempty)
    (test : I → EuclideanSpace ℂ Ω) (read : Ω → Bool)
    (seed : EuclideanSpace ℂ (Fin (2 * majorityPairs (searchWidth (Fintype.card I)) + 1) → Ω))
    (hs : ‖seed‖ = 1)
    (U : I → _ ≃ₗᵢ[ℂ] _)
    (hprep : ∀ i, U i seed = freshState (test i))
    (hnorm : ∀ i, ‖test i‖ = 1)
    (herr : ∀ i, ∑ y, (if read y ≠ decide (i ∈ A) then ‖test i y‖ ^ 2 else 0) ≤ (1 : ℝ) / 3) :
    (1 : ℝ) / 8 ≤ meanAcceptedMass A seed U (majority read) := by
  apply mean_accepted_mass_ge A hA seed hs U (majority read)
    ((2 : ℝ) / 3 * (8 / 9) ^ majorityPairs (searchWidth (Fintype.card I))) (by positivity)
  · intro i
    rw [hprep]
    exact fresh_majority_error _ read _ (test i) (hnorm i) (herr i)
  · exact majority_pairs_accuracy _

/-- Build the amplified search directly from the single-register controlled unitary family.
Each screening phase applies that family in every fresh register, phases by the majority,
and then applies the inverse family in every register. -/
theorem mean_accepted_mass_parallel [DecidableEq Ω] (A : Finset I) (hA : A.Nonempty)
    (M : I → Matrix Ω Ω ℂ) (hM : ∀ i, M i ∈ Matrix.unitaryGroup Ω ℂ)
    (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1) (read : Ω → Bool)
    (herr : ∀ i, ∑ y, (if read y ≠ decide (i ∈ A)
      then ‖(M i).toEuclideanLin seed y‖ ^ 2 else 0) ≤ (1 : ℝ) / 3) :
    let n := 2 * majorityPairs (searchWidth (Fintype.card I)) + 1
    let U := fun i => reversibleCheck (parallelCheck n (M i)) (parallel_check_unitary n _ (hM i))
    (1 : ℝ) / 8 ≤ meanAcceptedMass A (freshState seed) U (majority read) := by
  dsimp only
  apply mean_accepted_mass_majority A hA (fun i => (M i).toEuclideanLin seed) read
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [fresh_state_norm_sq, hs, one_pow, one_pow]
  · intro i
    exact parallel_check_apply _ (M i) seed
  · intro i
    exact ((reversibleCheck (M i) (hM i)).norm_map seed).trans hs
  · exact herr

/-- Check a measured candidate and return it together with the supplied witness. -/
def verifyCandidate (witness : I → Option W) (i : I) : Option (I × W) :=
  (witness i).map fun w => (i, w)

omit [Fintype I] [DecidableEq I] in
/-- A returned pair comes from the exact witness procedure. -/
theorem verify_candidate_sound (witness : I → Option W) (valid : I → W → Prop)
    (hsound : ∀ i w, witness i = some w → valid i w) (i : I) (out : I × W)
    (hout : verifyCandidate witness i = some out) : valid out.1 out.2 := by
  cases h : witness i with
  | none => simp [verifyCandidate, h] at hout
  | some w =>
    have heq : (i, w) = out := by simpa [verifyCandidate, h] using hout
    rw [← heq]
    exact hsound i w h

/-- Check every candidate directly in order. This is used in the size-zero and size-one
branches, where a coherent search is unnecessary. -/
def checkSmall (witness : I → Option W) (candidates : List I) : Option (I × W) :=
  candidates.findSome? (verifyCandidate witness)

omit [Fintype I] [DecidableEq I] in
/-- An empty candidate list fails without examining a candidate. -/
theorem check_small_empty (witness : I → Option W) :
    checkSmall witness [] = none := rfl

omit [Fintype I] [DecidableEq I] in
/-- A singleton search returns exactly the result of checking its single candidate. -/
theorem check_small_singleton (witness : I → Option W) (i : I) :
    checkSmall witness [i] = verifyCandidate witness i := by
  cases h : verifyCandidate witness i <;> simp [checkSmall, h]

/-- The exact witness procedure determines the event accepted after candidate measurement. -/
def verifiedCandidates (witness : I → Option W) : Finset I :=
  Finset.univ.filter fun i => (witness i).isSome

/-- Candidate readout followed by witness checking has the selected Born mass. -/
theorem verified_mass_eq (witness : I → Option W) (v : SearchSpace I Ω) :
    acceptedMass (verifiedCandidates witness) v =
      ∑ i, (if (verifyCandidate witness i).isSome then ‖v i‖ ^ 2 else 0) := by
  rw [accepted_mass_eq, verifiedCandidates, Finset.sum_filter]
  simp [verifyCandidate]

/-- If no candidate has a valid witness, the verified mass is zero for every state. -/
theorem verified_mass_eq_zero (witness : I → Option W) (valid : I → W → Prop)
    (hsound : ∀ i w, witness i = some w → valid i w)
    (hempty : ∀ i w, ¬ valid i w) (v : SearchSpace I Ω) :
    acceptedMass (verifiedCandidates witness) v = 0 := by
  have hz (i : I) : witness i = none := by
    cases h : witness i with
    | none => rfl
    | some w => exact False.elim (hempty i w (hsound i w h))
  simp [verified_mass_eq, verifyCandidate, hz]

omit [Fintype I] [DecidableEq I] in
/-- The first verified output is absent exactly when every measured candidate fails its check. -/
theorem check_small_eq_none (witness : I → Option W) (l : List I) :
    checkSmall witness l = none ↔ ∀ i ∈ l, witness i = none := by
  simp [checkSmall, verifyCandidate]

/-- The failure bound for repeated fresh attempts with the same per-attempt failure
probability. The product is the independent reset law. -/
theorem repeated_failure_le (f : ℝ) (hf : 0 ≤ f) (h : f ≤ 7 / 8) (s : ℕ) :
    (∏ _j ∈ Finset.range s, f) ≤ (7 / 8 : ℝ) ^ s := by
  simpa using pow_le_pow_left₀ hf h s

omit [DecidableEq I] in
/-- The product law for independent measured candidates assigns the all-rejected event
exactly the single-attempt rejection mass raised to the number of attempts. -/
theorem independent_rejection_mass (witness : I → Option W) (weight : I → ℝ) (s : ℕ) :
    (∑ x : Fin s → I, ∏ j, (if witness (x j) = none then weight (x j) else 0)) =
      (∑ i, (if witness i = none then weight i else 0)) ^ s := by
  classical
  exact (Fintype.sum_pow (fun i => if witness i = none then weight i else 0) s).symm

omit [DecidableEq I] in
/-- Repetition of a normalized candidate law with verified success at least one eighth
fails with probability at most (7/8)^s. -/
theorem verified_retry_failure (witness : I → Option W) (weight : I → ℝ)
    (hnonneg : ∀ i, 0 ≤ weight i) (hnorm : ∑ i, weight i = 1)
    (hsuccess : (1 : ℝ) / 8 ≤ ∑ i ∈ verifiedCandidates witness, weight i) (s : ℕ) :
    (∑ x : Fin s → I, ∏ j, (if witness (x j) = none then weight (x j) else 0))
      ≤ (7 / 8 : ℝ) ^ s := by
  rw [independent_rejection_mass]
  apply pow_le_pow_left₀
  · exact Finset.sum_nonneg fun i _ => by split <;> simp [hnonneg]
  · have htotal : (∑ i, (if witness i = none then weight i else 0)) +
        (∑ i ∈ verifiedCandidates witness, weight i) = 1 := by
      rw [verifiedCandidates, Finset.sum_filter, ← Finset.sum_add_distrib, ← hnorm]
      exact Finset.sum_congr rfl fun i _ => by cases witness i <;> simp
    linarith

/-- Candidate probabilities after sampling the iteration count and measuring the candidate
register, with the record register marginalized. -/
noncomputable def sampledCandidateMass (seed : EuclideanSpace ℂ Ω)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω)
    (read : Ω → Bool) (i : I) : ℝ :=
  let m := searchWidth (Fintype.card I)
  (∑ j ∈ Finset.range m, ‖noisyIterate seed U read j i‖ ^ 2) / (m : ℝ)

/-- The candidate law is normalized when there is a candidate and the workspace is initialized
in a unit state. -/
theorem sampled_candidate_mass_total (hI : 0 < Fintype.card I)
    (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool) :
    ∑ i, sampledCandidateMass seed U read i = 1 := by
  unfold sampledCandidateMass
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← PiLp.norm_sq_eq_of_L2, noisy_iterate_norm hI seed hs U read, one_pow]
  simp [(search_width_pos (Fintype.card I)).ne']

/-- Summing candidate probabilities over the acceptance set gives the mean verified success. -/
theorem sampled_candidate_mass_event (A : Finset I) (seed : EuclideanSpace ℂ Ω)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool) :
    (∑ i ∈ A, sampledCandidateMass seed U read i) = meanAcceptedMass A seed U read := by
  unfold sampledCandidateMass meanAcceptedMass
  simp_rw [accepted_mass_eq]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Fresh independent runs of the approximate Grover schedule reject all measured candidates
with probability at most (7/8)^s when the exact verifier accepts at least one candidate and
the coherent phase meets the accuracy budget. -/
theorem grover_retry_failure (witness : I → Option W) (hA : (verifiedCandidates witness).Nonempty)
    (seed : EuclideanSpace ℂ Ω) (hs : ‖seed‖ = 1)
    (U : I → EuclideanSpace ℂ Ω ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω) (read : Ω → Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (herr : ∀ i, ∑ y, (if read y ≠ decide (i ∈ verifiedCandidates witness)
      then ‖U i seed y‖ ^ 2 else 0) ≤ δ)
    (hbudget : 4 * (searchWidth (Fintype.card I) : ℝ) * √δ ≤ 1 / 8) (s : ℕ) :
    (∑ x : Fin s → I,
      ∏ j, (if witness (x j) = none then sampledCandidateMass seed U read (x j) else 0))
      ≤ (7 / 8 : ℝ) ^ s := by
  apply verified_retry_failure
  · intro i
    unfold sampledCandidateMass
    positivity
  · exact sampled_candidate_mass_total
      ((Finset.card_pos.mpr hA).trans_le (Finset.card_le_univ _)) seed hs U read
  · rw [sampled_candidate_mass_event]
    exact mean_accepted_mass_ge _ hA seed hs U read δ hδ herr hbudget

/-- Calls made per attempted iteration count, followed by one exact witness check. -/
structure CheckerCalls where
  forward : ℕ
  inverse : ℕ
  witness : ℕ

/-- The call ledger for one attempt with j iterations and an odd majority of 2r + 1. -/
def attemptCalls (r j : ℕ) : CheckerCalls :=
  ⟨j * (2 * r + 1), j * (2 * r + 1), 1⟩

/-- A deterministic budget for s attempts, each using an iteration count below m. -/
def retryBudget (r m s : ℕ) : CheckerCalls :=
  ⟨s * (m - 1) * (2 * r + 1), s * (m - 1) * (2 * r + 1), s⟩

/-- The summed forward, inverse, and witness costs respect their separate budgets. -/
theorem attempt_calls_sum_le (r m s : ℕ) (count : Fin s → Fin m) :
    (∑ a, (attemptCalls r (count a)).forward) ≤ (retryBudget r m s).forward ∧
      (∑ a, (attemptCalls r (count a)).inverse) ≤ (retryBudget r m s).inverse ∧
      (∑ a, (attemptCalls r (count a)).witness) = (retryBudget r m s).witness := by
  have h : (∑ a : Fin s, (count a : ℕ) * (2 * r + 1)) ≤ s * (m - 1) * (2 * r + 1) := by
    rw [← Finset.sum_mul]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ∑ _a : Fin s, (m - 1) := Finset.sum_le_sum fun a _ => by
        have := (count a).isLt
        omega
      _ = _ := by simp
  exact ⟨h, h, by simp [attemptCalls, retryBudget]⟩

end Qatlib.Concepts.AmplitudeSearch.RobustVerify
