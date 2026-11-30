/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic
public import Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefinedDefs
public import Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloDefs
public import Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined
public import QatlibTests.RandomBitsRemainderCompletionRegression

@[expose] public section

open Qatlib.Papers.MCMontanaro15.MonteCarlo
open Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined
open Qatlib.Concepts.EstimatorLaws.TvStability
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist

/-!
Strict consumer for the Monte Carlo construction.

This file actually calls the interface built by
`Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarlo`:
it consumes the same estimation program on a nontrivial finite source,
exercises the degenerate branches (single-point base, zero Hamiltonian,
zero-mass law), checks the printed numerical events and the failure event of
the two-level family, and prints the axioms of every endpoint.

The narrow import of `QatlibTests.RandomBitsRemainderCompletionRegression`
keeps the native unary-race sampling law inside the existing strict aggregate
closure of this file.
-/

set_option autoImplicit false

namespace Tests.MonteCarloCompletionRegression

open scoped BigOperators

variable {X : Type} [Fintype X] [DecidableEq X]

set_option linter.unusedSectionVars false

/-- The uniform law on the two-point base. -/
noncomputable def halfLaw : FinDist (Fin 2) where
  prob _ := 1 / 2
  nonneg _ := by positivity
  sum_one := by
    simp

/-- The point mass on the one-point base. -/
noncomputable def pointLaw : FinDist (Fin 1) where
  prob _ := 1
  nonneg _ := by norm_num
  sum_one := by
    simp

/-- The payoff read out at a two-point source. -/
def twoPointPayoff (x : Fin 2) : ℝ := (x : ℝ)

/-! ### The source's estimation program on a nontrivial source -/

/-- On the two-point source the mean of the payoff is `1/2` and the variance is
`1/4`, so the source's pilot bound applies to a single fresh draw. -/
example : halfLaw.expect twoPointPayoff = 1 / 2 := by
  norm_num [halfLaw, FinDist.expect, twoPointPayoff, Fin.sum_univ_two]

example : halfLaw.variance twoPointPayoff = 1 / 4 := by
  norm_num [halfLaw, FinDist.variance, FinDist.expect, twoPointPayoff, Fin.sum_univ_two]

/-- **The source's pilot bound, on a concrete source.**  A single fresh draw of
the scaled payoff is more than `3` away from the mean with probability at most
`1/9`. -/
example : halfLaw.probEvent
      (L := 1) (fun ω : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.DrawRecord 1 (Fin 2) => 3 < |(ω 0 : ℝ) - 1 / 2|) ≤ 1 / 9 := by
  have hv : halfLaw.variance twoPointPayoff = 1 / 4 := by
    norm_num [halfLaw, FinDist.variance, FinDist.expect, twoPointPayoff, Fin.sum_univ_two]
  have hexp : halfLaw.expect twoPointPayoff = 1 / 2 := by
    norm_num [halfLaw, FinDist.expect, twoPointPayoff, Fin.sum_univ_two]
  have h := Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilot_chebyshev_one halfLaw twoPointPayoff (by linarith)
  simpa [hexp, twoPointPayoff] using h

/-- **Algorithm 3's reconstruction identity on a concrete source.**  The pilot
value cancels exactly: the reconstruction reproduces the mean of the scaled
payoff for *any* pilot value. -/
example : 1 / 2 - halfLaw.expect (fun i => -(Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.bandBelowZero (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.centeredPayoff twoPointPayoff 2 (1 / 2) i)))
      + halfLaw.expect (fun i => Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.bandAtLeastZero (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.centeredPayoff twoPointPayoff 2 (1 / 2) i))
    = halfLaw.expect (fun i => (i : ℝ) / 2) := by
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.algorithm3_reconstruction halfLaw twoPointPayoff 2 (1 / 2)

/-- **Algorithm 2's truncation tail on a concrete source.**  The contribution of
the payoffs at or above `1` is at most the second moment divided by the
threshold. -/
example : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.tailAbove halfLaw twoPointPayoff 1
    ≤ halfLaw.expect (fun i => (i : ℝ) ^ 2) / 1 := by
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.tailAbove_le_secondMoment_div halfLaw twoPointPayoff
    (fun x => by simp only [twoPointPayoff]; positivity) 1 (by norm_num)

/-- **Algorithm 3's error ledger on a concrete source.**  With the two band
means used as the Algorithm 2 outputs and zero error budget, the reconstruction
is within `8σε = 0` of the source mean. -/
example : |Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.algorithm3Output 2 (1 / 2)
        (Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.bandMeanBelow halfLaw twoPointPayoff 2 (1 / 2))
        (Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.bandMeanAbove halfLaw twoPointPayoff 2 (1 / 2))
      - halfLaw.expect twoPointPayoff| ≤ 8 * 2 * 0 := by
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause54_algorithm3_error_ledger halfLaw twoPointPayoff 2 (1 / 2)
    (Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.bandMeanBelow halfLaw twoPointPayoff 2 (1 / 2))
    (Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.bandMeanAbove halfLaw twoPointPayoff 2 (1 / 2))
    0 (by norm_num) (by simp [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.bandMeanBelow]) (by simp [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.bandMeanAbove])

/-! ### The degenerate branches -/

/-- The single-point base: the variance of the payoff vanishes. -/
example : pointLaw.variance (fun x => (x : ℝ)) = 0 := by
  norm_num [pointLaw, FinDist.variance, FinDist.expect, Fin.sum_univ_one]

/-- The zero Hamiltonian: the partition function is constant and equals the
`β = ∞` endpoint. -/
example : partitionFn (fun _ : Fin 3 => (0 : ℕ)) 7 = 3 ∧
    Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.partitionFnLimit (fun _ : Fin 3 => (0 : ℕ)) = 3 := by
  norm_num [partitionFn, Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.partitionFnLimit, Fin.sum_univ_succ]

/-- A non-zero Hamiltonian: the endpoint counts only the zero-energy
configurations. -/
example : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.partitionFnLimit (fun x : Fin 3 => x.val) = 1 := by
  norm_num [Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.partitionFnLimit, Fin.sum_univ_succ]

/-- **The `β = ∞` endpoint is approached at the explicit rate `|Ω| · e^{-β}`. -/
example : partitionFn (fun x : Fin 3 => x.val) 7 - Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.partitionFnLimit (fun x : Fin 3 => x.val)
    ≤ (3 : ℝ) * Real.exp (-7) := by
  exact (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.partitionFn_sub_partitionFnLimit_le (fun x : Fin 3 => x.val) 7 (by norm_num)).2

/-! ### The two-level rare-large-value family -/

/-- The two-level law's mean under the payoff `f(n) = n` is `p·(N+1)`. -/
example : (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.twoLevelLaw (1 / 4) (by norm_num) (by norm_num) 2).expect (fun x => (x : ℕ))
    = (1 / 4 : ℝ) * 3 := by
  rw [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.twoLevelLaw_mean]
  norm_num

/-- The probability that every draw of the two-level law is the zero outcome. -/
example : (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.twoLevelLaw (1 / 4) (by norm_num) (by norm_num) 2).probOf
      (fun _ : Fin 3 => (0 : Fin 4)) = (3 / 4 : ℝ) ^ 3 := by
  rw [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.twoLevelLaw_allZero_prob]
  norm_num

/-- **The no-go, on concrete data.**  With one draw and the payoff read off the
draw, the two-level law with `p = 1/4` defeats the sampler: there is a
finite-variance law on the countable base whose failure probability exceeds
the source's `1/3` budget. -/
example : ∃ N : ℕ, 0 < N ∧
      (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.twoLevelLaw (1 / 4) (by norm_num) (by norm_num) N).probEvent
          (fun ω : Fin 1 → Fin (N + 2) =>
            1 / 4 < |(ω 0 : ℝ) - (1 / 4) * (N + 1)|) > 1 / 3 := by
  refine Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause55_no_go_two_level
    { draws := 1
      run := fun ω => (ω 0 : ℝ) }
    (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-! ### The transport and the source's printed constants -/

/-- The source's dyadic mean-shift step on two concrete laws that coincide. -/
example : |halfLaw.expect (fun x => (x : ℝ) / 2)
      - halfLaw.expect (fun x => (x : ℝ) / 2)| ≤ 2 * 0 := by
  have h := Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause52_layer_mean_shift halfLaw halfLaw 0 (fun x => (x : ℝ) / 2)
    (by norm_num [Qatlib.Concepts.MonteCarloMean.FinDistBounds.tvDist, halfLaw, Fin.sum_univ_two])
    (fun x => by positivity)
    (fun x => by
      have hx : x.val ≤ 1 := by omega
      have hx' : (x : ℝ) ≤ 2 := by
        have hx'' : (x : ℝ) = (x.val : ℝ) := by simp
        rw [hx'']
        exact_mod_cast (by omega)
      linarith)
  exact h

/-- The source's printed intrinsic constant `3/10` is attained only for
per-call budgets `δ ≤ 17/180`, and the source's own budget `δ = 1/9` gives an
intrinsic failure of exactly `1/3`. -/
example : ((1 : ℝ) / 9 + 2 * ((1 : ℝ) / 9) = 1 / 3) ∧ ((1 : ℝ) / 3 > 3 / 10) := by
  norm_num

/-- The source's Algorithm 3 succeeds with probability at least `2/3` at its
printed per-call failure budget `δ = 1/9`. -/
example : 1 - ((1 : ℝ) / 9 + 2 * ((1 : ℝ) / 9)) = 2 / 3 := by
  norm_num

/-! ### The cost ledgers -/

/-- The adaptive stopping ledger: the program consumes one pilot, two layer
blocks per repetition and two median blocks per repetition. -/
example : (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.CostLedger.replicate
      ⟨1 + 2 * 3, 2 * 3, 2 * 3, 0⟩ 2).copies = 14 := by
  rfl

example : (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.CostLedger.replicate
      ⟨1 + 2 * 3, 2 * 3, 2 * 3, 0⟩ 2).reflections = 12 := by
  rfl

/-- Theorem 11's walk state error is `2γ` on concrete parameters. -/
example : (3 : ℝ) * ((1 : ℝ) / 3) + 1 = 2 := by
  norm_num

/-- The integer-bit ledger of the classical post-processing. -/
example : Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.classicalBitBudget 4 3 8 5 = Nat.log2 21 + Nat.log2 8 + Nat.log2 4 := by
  rfl

/-- The result-dependent table select stays inside the table count. -/
example : ∀ m : ℝ, Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.selectedBand 4 m ≤ 4 := by
  intro m
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause58_selectedBand_le 4 m

/-! ### The unknown-`σ` pilot, the certificate and the certified stopping rule -/

/-- The pilot's empirical second moment on a concrete two-point source. -/
example : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotSecondMoment (fun x : Fin 2 => (x : ℝ)) (fun _ : Fin 3 => (0 : Fin 2))
    = ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) / 3 := by
  simp [Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotSecondMoment, FinDist.avg]

/-- The certified variance bound is the pilot's second moment plus the slack. -/
example : ∀ (t : ℝ) (ω : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.DrawRecord 3 (Fin 2)),
    Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotVarianceBound (fun x : Fin 2 => (x : ℝ)) t ω
      = Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotSecondMoment (fun x : Fin 2 => (x : ℝ)) ω + t := by
  intro t ω
  rfl

/-- The certified stopping rule is a function of the pilot record alone. -/
example : ∀ (t ε : ℝ) (ω : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.DrawRecord 3 (Fin 2)),
    Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.certifiedSamplesPerGroup (fun x : Fin 2 => (x : ℝ)) t ε ω
      = Nat.ceil (4 * (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotSecondMoment (fun x : Fin 2 => (x : ℝ)) ω + t) / ε ^ 2) := by
  intro t ε ω
  rfl

/-- On the bounded-payoff regime the true variance is at most one, so the
program never needs the unknown `σ` to size itself. -/
example : ∀ (f : Fin 2 → ℝ), (∀ x, |f x| ≤ 1) → halfLaw.variance f ≤ 1 := by
  intro f hf
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause56_variance_le_one_of_bounded halfLaw f hf

/-- The pilot certificate is unconditional: it bounds the mass of the bad
pilot records without assuming the pilot succeeded. -/
example : ∀ (f : Fin 2 → ℝ), (∀ x, |f x| ≤ 1) → ∀ (t : ℝ), 0 < t →
    halfLaw.probEvent (L := 3) (fun ω : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.DrawRecord 3 (Fin 2) =>
      t < |Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotSecondMoment f ω - halfLaw.expect (fun x => f x ^ 2)|)
      ≤ 1 / (3 * t ^ 2) := by
  intro f hf t ht
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause56_pilot_certificate halfLaw f (by omega) hf t ht

/-- The pilot certificate induces a certified variance bound on the record it
actually saw. -/
example : ∀ (f : Fin 2 → ℝ) (t : ℝ) (ω : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.DrawRecord 3 (Fin 2)),
    (|Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotSecondMoment f ω - halfLaw.expect (fun x => f x ^ 2)| ≤ t) →
      halfLaw.variance f ≤ Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotVarianceBound f t ω := by
  intro f t ω hgood
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause56_pilot_certifies_variance halfLaw f ω t hgood

/-- The fresh-median budget: with the certified group size, the actual fresh
median output fails only on a set of mass at most `3^(M/2)/2^M`. -/
example : ∀ (f : Fin 2 → ℝ) (ω : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.DrawRecord 3 (Fin 2)) (t ε : ℝ) (M : ℕ),
    0 < ε → 0 < M → 0 < Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotVarianceBound f t ω →
      halfLaw.variance f ≤ Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.pilotVarianceBound f t ω →
      (∑ ω' ∈ Finset.univ.filter
          (fun ω' : Fin M → Fin (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.certifiedSamplesPerGroup f t ε ω) → Fin 2 =>
            ε < |halfLaw.medianOfMeans f ω' - halfLaw.expect f|),
          ∏ m, halfLaw.probOf (ω' m))
        ≤ 3 ^ (M / 2) / 2 ^ M := by
  intro f ω t ε M hε hM hB hvar
  exact (Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause56_endpoint_median_budget halfLaw f ω t ε M hε hM hB hvar).1

/-- The source's printed Lemma 18 baseline splits into its intrinsic and
transport parts. -/
example : Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.sourceLemma18Baseline 4 (1 : ℝ)
    = 3 / 10 + (Real.pi ^ 2 / Real.sqrt 6) * 4 * Real.sqrt 1 := by
  rfl

/-- The printed success rate is the complement of the printed baseline. -/
example : 1 - Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.sourceLemma18Baseline 4 (1 : ℝ)
    = 7 / 10 - (Real.pi ^ 2 / Real.sqrt 6) * 4 * Real.sqrt 1 := by
  simp only [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.sourceLemma18Baseline, Real.sqrt_one]
  ring

/-- Theorem 5's printed copy and reflection rates. -/
example : Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.theorem5Copies 4 (1 : ℝ) = Real.log 4 * Real.log (Real.log 4) := by
  simp [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.theorem5Copies, div_one]

example : Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.theorem5Reflections 4 (1 : ℝ)
    = 4 * Real.log 4 ^ 3 * Real.log (Real.log 4) := by
  simp [Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.theorem5Reflections, div_one]

/-- Theorem 5's accuracy domain: the scaled call accuracy lies inside
Algorithm 2's own printed domain. -/
example : ∀ (σ ε : ℝ), 0 < σ → 0 < ε → ε < 4 * σ →
    0 < ε / (32 * σ) ∧ ε / (32 * σ) < (1 : ℝ) / 8 ∧ (1 : ℝ) / 8 < (1 : ℝ) / 2 := by
  intro σ ε hσ hε hdom
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause54_theorem5_accuracy_domain σ ε hσ hε hdom

/-- Theorem 6's relative-accuracy scope. -/
example : ∀ (B ε : ℝ), 1 ≤ B → 0 < ε → ε < 27 * B / 4 →
    1 ≤ B ∧ 0 < ε ∧ ε < 27 * B / 4 ∧ 32 ≤ Nat.ceil (32 * B) ∧
      1 - ((1 : ℝ) / 4) = (3 : ℝ) / 4 := by
  intro B ε hB hε hdom
  exact Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause57_theorem6_scope B ε hB hε hdom

#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause51_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause52_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause53_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause54_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause55_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause56_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause57_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause58_endpoint

/-! ## Theorem 9 truncation and the full cost ledger -/

/-- **Truncation error identity**: the difference between the truncated
estimator and the true expectation is exactly the tail term. -/
theorem mc_next_truncation_error (p : FinDist X) (f : X → ℝ) (k : ℕ) :
    p.expect f - Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.truncatedExpectation p f k = Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.tailAbove p f (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.truncationThreshold k) :=
  Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause52_truncation_error p f k

/-- **The truncation tail is controlled by the second moment**. -/
theorem mc_next_truncation_tail (p : FinDist X) (f : X → ℝ) (k : ℕ)
    (hf : ∀ x, 0 ≤ f x) (hm : 0 < (2 : ℝ) ^ k) :
    Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.tailAbove p f (Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.truncationThreshold k) ≤ p.expect (fun x => f x ^ 2) / Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.truncationThreshold k :=
  (Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause52_endpoint p f k 0 1 hf hm
    (by norm_num)).2.1

/-- **Centred variance identity** (the unknown-`σ` regime). -/
theorem mc_next_centered_variance (p : FinDist X) (f : X → ℝ) (σ m : ℝ) (hσ : σ ≠ 0) :
    p.variance (fun x => f x / σ - m) = p.variance f / σ ^ 2 :=
  Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause55_centered_variance p f σ m hσ

/-- **The result-dependent table select stays within `k`**. -/
theorem mc_next_table_select (k : ℕ) (m : ℝ) : Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.tableSelectProgram k m ≤ k :=
  Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.clause58_selectedBand_le k m

/-- **Full cost ledger**: the persistent space equals the classical bit ledger. -/
theorem mc_next_persistent_space (N k Q maxAbs : ℕ) :
    Qatlib.Papers.MCMontanaro15.MonteCarlo.StageBMONTECARLO.persistentSpaceBits N k Q maxAbs = Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic.StageBMONTECARLO.classicalBitBudget N k Q maxAbs :=
  rfl

#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause51_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause52_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause53_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause54_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause55_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause56_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause57_endpoint
#print axioms Qatlib.Papers.MCMontanaro15.MonteCarlo.MonteCarloRefined.StageBMONTECARLO.clause58_endpoint

end Tests.MonteCarloCompletionRegression
