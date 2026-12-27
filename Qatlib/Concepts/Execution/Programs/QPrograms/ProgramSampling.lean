/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.CopyPOVM
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.FiniteHoeffding

@[expose] public section

/-!
# Estimating an expectation by repeated execution of a query program

Each shot runs the same word and decoder on a fresh copy of a normalized input.
The joint input is the tensor power `copies ψ (1 * n)`. Independence follows from the
product measurement on these copies. Coherent repetition on one register and adaptive
reuse of a measured register fall outside this model.

A single-shot bias of at most `η ≥ 0` and a sampling tolerance `ε > 0` give absolute error
strictly below `ε + η` except with probability at most `δ`. The confidence bound is
informative for `0 < δ < 1`. For example, a score in `[0, 1]` can use the bias bound
`p.queries * ‖U - V‖` from `Program.expectation_sub_le_queries` in `ProgramStability`
when sampling with unitary `U` and targeting the expectation for unitary `V`.

## Main statements

* `Program.samplePOVM_weight` identifies the joint trace with the product of the
  one-shot output probabilities.
* `Program.sample_mean_failure` bounds the failure probability at a given sample size.
* `Program.sample_mean_resources` gives a sufficient positive sample size, the success
  probability and the total query and gate counts of the same schedule.

Counts cover explicit matrix instructions and oracle calls in the scheduled words.
Input preparation outside the word, measurement and classical decoding are uncharged.
These are sufficient resources for this estimator. No optimality claim is made.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding (Copies copies)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (avg)

namespace Qatlib.Concepts.ProgramKit.Program

variable {I O : Type*} [Fintype I] [DecidableEq I] (p : Program I O)

/-- Schedule one independent execution of the fixed program at each position. -/
def shots (n : ℕ) : Fin n → Program I O := fun _ => p

variable [Fintype O] [DecidableEq O] {U : Matrix I I ℂ} {ψ : QState I}

/-- The finite law of the decoded output on a normalized input. -/
noncomputable def outputDist (hU : U ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ) :
    FinDist O where
  prob := p.prob U ψ
  nonneg := p.prob_nonneg U ψ
  sum_one := p.sum_prob hU hψ

/-- The input POVM for a record of `n` shots, one copy per position. -/
noncomputable def samplePOVM (hU : U ∈ Matrix.unitaryGroup I ℂ) (n : ℕ) :
    POVM (Fin n → O) (Copies I (1 * n)) :=
  CopyPOVM.batch n (fun i => CopyPOVM.single ((p.shots n i).povm hU))

/-- Tracing the scheduled POVM on the tensor input gives the independent product law,
including the empty record at `n = 0`. -/
theorem samplePOVM_weight (hU : U ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    {n : ℕ} (ω : Fin n → O) :
    Effects.weight (p.samplePOVM hU n) (copies ψ (1 * n)) ω =
      ((p.outputDist hU hψ).probOf ω : ℂ) := by
  rw [samplePOVM, CopyPOVM.weight_batch]
  simp only [shots, CopyPOVM.weight_single, povm_weight, FinDist.probOf, outputDist,
    Complex.ofReal_prod]

/-- Event weight under the joint measurement on the tensor input. It is a probability
for normalized `ψ`. -/
noncomputable def sampleProb (hU : U ∈ Matrix.unitaryGroup I ℂ) (ψ : QState I)
    {n : ℕ} (E : (Fin n → O) → Prop) [DecidablePred E] : ℝ :=
  ∑ ω ∈ Finset.univ.filter E, (Effects.weight (p.samplePOVM hU n) (copies ψ (1 * n)) ω).re

/-- Any decidable event in the physical record has the corresponding finite product
probability. -/
theorem sampleProb_eq (hU : U ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    {n : ℕ} (E : (Fin n → O) → Prop) [DecidablePred E] :
    p.sampleProb hU ψ E = (p.outputDist hU hψ).probEvent E := by
  simp only [sampleProb, samplePOVM_weight p hU hψ, Complex.ofReal_re, FinDist.probEvent]

/-- For a given positive sample size, bound the probability of absolute error at least
`ε + η` relative to `θ`. The bias hypothesis implies `0 ≤ η`. It holds with `η = 0` when
the target is the single-shot expectation. The range assumption is only on decoded
outputs of positive probability. -/
theorem sample_mean_failure (hU : U ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    (f : O → ℝ) {a b θ η : ℝ}
    (hf : ∀ o, 0 < p.prob U ψ o → f o ∈ Set.Icc a b)
    (hbias : |(p.outputDist hU hψ).expect f - θ| ≤ η)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : (b - a) ^ 2 * Real.log (2 / δ) ≤ 2 * n * ε ^ 2) :
    p.sampleProb hU ψ (fun ω : Fin n → O => ε + η ≤ |avg f ω - θ|) ≤ δ := by
  rw [p.sampleProb_eq hU hψ]
  let q := p.outputDist hU hψ
  refine le_trans ?_ (q.hoeffding_avg_of_samples f hf hn hε hδ hs)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp hω
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    exact le_of_add_le_add_right (h.trans ((abs_sub_le _ (q.expect f) _).trans
      (add_le_add le_rfl hbias)))
  · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => q.nonneg _

/-- A sufficient number of shots at sampling tolerance `ε > 0` and failure budget
`δ > 0` for scores in `[a, b]`. At zero width a single shot suffices. -/
noncomputable def meanShots (a b ε δ : ℝ) : ℕ :=
  max 1 ⌈(b - a) ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2)⌉₊

/-- The schedule selected by `meanShots` attains absolute error strictly below `ε + η`
with probability at least `1 - δ`. Each scheduled position uses one fresh input and
executes the program once. The summed query, gate and instruction counts refer to
those same positions. -/
theorem sample_mean_resources (hU : U ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    (f : O → ℝ) {a b θ η : ℝ}
    (hf : ∀ o, 0 < p.prob U ψ o → f o ∈ Set.Icc a b)
    (hbias : |(p.outputDist hU hψ).expect f - θ| ≤ η)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let n := meanShots a b ε δ
    0 < n ∧
    1 - δ ≤ p.sampleProb hU ψ (fun ω : Fin n → O => |avg f ω - θ| < ε + η) ∧
    (∑ i, (p.shots n i).queries) = n * p.queries ∧
    (∑ i, (p.shots n i).gates) = n * p.gates ∧
    (∑ i, (p.shots n i).size) = n * p.size := by
  intro n
  have hn : 0 < n := le_max_left 1 _
  refine ⟨hn, ?_, by simp [shots]⟩
  have hs : (b - a) ^ 2 * Real.log (2 / δ) ≤ 2 * n * ε ^ 2 := by
    have h : (b - a) ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) ≤ n :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [mul_comm (2 : ℝ) (n : ℝ), mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp h
  have hbad := p.sample_mean_failure hU hψ f hf hbias hn hε hδ hs
  rw [p.sampleProb_eq hU hψ] at hbad ⊢
  let q := p.outputDist hU hψ
  have htotal := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : Fin n → O => ε + η ≤ |avg f ω - θ|) q.probOf
  rw [q.sum_probOf] at htotal
  simp only [not_le] at htotal
  exact sub_le_iff_le_add'.mpr (htotal.ge.trans (add_le_add hbad le_rfl))

end Qatlib.Concepts.ProgramKit.Program
