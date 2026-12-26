/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramKit
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.HybridError
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.PureStateTV

@[expose] public section

/-!
# Oracle errors after classical decoding

Replacing a unitary in a fixed query program changes its entire output distribution
by at most the query count times the operator error, in total variation. This
includes decoders that discard wires or merge several basis outcomes. Any
continuation valued in the unit interval satisfies the same bound.

The pure-state distinguishability estimate uses [Watrous2018].

## Main statements

* `Program.tv_le_queries` propagates operator error to the decoded distribution.
* `Program.expectation_sub_le_queries` controls a bounded continuation.
* `Program.prob_sub_le_queries` specializes to one output.

## References

* [Watrous, 2018][Watrous2018]
-/

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds Qatlib.Concepts.LchsSimulation.StaticLchs
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Concepts.ProgramKit

variable {I : Type} {O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

omit [Fintype O] [DecidableEq O] in
private theorem born_tv_le_norm {ψ φ : QState I} (hψ : Normalized ψ) (hφ : Normalized φ) :
    (1 / 2 : ℝ) * ∑ i, |BornProb ψ i - BornProb φ i| ≤ ‖toEuclidean_fromVec (ψ - φ)‖ := by
  have h := pureState_born_tv_le_sqrt_fidelity 1 (Submonoid.one_mem _) ψ φ hψ hφ
  rw [applyGate_one, applyGate_one] at h
  apply h.trans
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  have hd : toEuclidean_fromVec (ψ - φ) =
      toEuclidean_fromVec ψ - toEuclidean_fromVec φ := rfl
  rw [hd, norm_sub_sq (𝕜 := ℂ), inner_euclidean_fromVec,
    (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ,
    (normalized_iff_norm_toEuclidean_fromVec φ).mp hφ]
  change 1 - _ ≤ 1 ^ 2 - 2 * (Inner ψ φ).re + 1 ^ 2
  linarith [Complex.re_le_norm (Inner ψ φ), sq_nonneg (‖Inner ψ φ‖ - 1)]

/-- Grouping basis outcomes by a common deterministic decoder preserves
the Euclidean upper bound on total variation. -/
theorem decoded_tv_le_norm (d : I → O) {ψ φ : QState I} (hψ : Normalized ψ) (hφ : Normalized φ) :
    (1 / 2 : ℝ) * ∑ o,
      |MeasureProb ψ (Finset.univ.filter fun i => d i = o) -
        MeasureProb φ (Finset.univ.filter fun i => d i = o)| ≤
      ‖toEuclidean_fromVec (ψ - φ)‖ := by
  apply le_trans _ (born_tv_le_norm hψ hφ)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Finset.sum_fiberwise Finset.univ d (fun i => |BornProb ψ i - BornProb φ i|)]
  apply Finset.sum_le_sum
  intro o _
  rw [MeasureProb, MeasureProb, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

omit [DecidableEq O] in
/-- The expected success of any subsequent experiment in [0,1] changes
by at most the total variation of the observation law. Only equality of
the two total masses is required. -/
theorem expectation_sub_le_tv (p q f : O → ℝ) (hm : ∑ i, p i = ∑ i, q i)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i, p i * f i) - ∑ i, q i * f i| ≤ (1 / 2 : ℝ) * ∑ i, |p i - q i| := by
  have he : (∑ i, p i * f i) - ∑ i, q i * f i =
      ∑ i, (p i - q i) * (f i - 1 / 2) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    ring
  rw [he, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [(hf i).1], by linarith [(hf i).2]⟩) (abs_nonneg _)

/-- An individual decoded outcome inherits a total variation bound. -/
theorem component_sub_le_tv (p q : O → ℝ) (hm : ∑ i, p i = ∑ i, q i) (o : O) :
    |p o - q o| ≤ (1 / 2 : ℝ) * ∑ i, |p i - q i| := by
  simpa using expectation_sub_le_tv p q (fun i => if i = o then 1 else 0) hm
    (by intro i; split <;> simp)

namespace Program

variable (p : Program I O) {U V : Matrix I I ℂ} {ψ : QState I}

/-- Operator error accumulates at most once per query, even for the
joint law of all output labels. The norm on matrices is the L2 operator norm. -/
theorem tv_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ) :
    (1 / 2 : ℝ) * ∑ o, |p.prob U ψ o - p.prob V ψ o| ≤ p.queries * ‖U - V‖ := by
  have ht := norm_run_sub_run_le_queryCount U V p.word ψ hU hV p.unitary
  rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, mul_one] at ht
  exact (decoded_tv_le_norm p.decode (p.normalized hU hψ) (p.normalized hV hψ)).trans ht

/-- Propagate a unitary replacement through a bounded classical continuation. -/
theorem expectation_sub_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    (f : O → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ o, p.prob U ψ o * f o) - ∑ o, p.prob V ψ o * f o| ≤ p.queries * ‖U - V‖ :=
  (expectation_sub_le_tv _ _ f ((p.sum_prob hU hψ).trans (p.sum_prob hV hψ).symm) hf).trans
    (p.tv_le_queries hU hV hψ)

/-- Bound the probability change at one decoded label by the number of
oracle calls times the operator norm error. -/
theorem prob_sub_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ) (o : O) :
    |p.prob U ψ o - p.prob V ψ o| ≤ p.queries * ‖U - V‖ :=
  (component_sub_le_tv _ _ ((p.sum_prob hU hψ).trans (p.sum_prob hV hψ).symm) o).trans
    (p.tv_le_queries hU hV hψ)

end Program

end Qatlib.Concepts.ProgramKit
