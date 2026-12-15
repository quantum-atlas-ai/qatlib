/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Independent pair moments for Hilbert–Schmidt estimation

[WadhwaChen2026StateTesting], Lemma 4.5 of the
[fixed preprint](https://arxiv.org/pdf/2604.07460v2).
Represent the Hermitian difference estimates by their real Hilbert–Schmidt
coordinates. For one pair of independent estimates, the first moment is
the squared length of the mean and the second moment is the sum of squares
of the coordinate second-moment matrix. These identities supply the
equal-pair contribution to the variance calculation.
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.StateTesting26

variable {Ω K : Type*} [Fintype Ω] [Fintype K]

/-- The pair score is the Euclidean inner product of the two coordinate estimates. -/
def pairScore (estimate : Ω → K → ℝ) (x y : Ω) : ℝ :=
  ∑ k, estimate x k * estimate y k

/-- Expectation against the product of two copies of the finite law. -/
def pairExpectation (law : FinDist Ω) (score : Ω → Ω → ℝ) : ℝ :=
  law.expect fun x => law.expect fun y => score x y

private theorem expect_sum (law : FinDist Ω) (f : K → Ω → ℝ) :
    (law.expect fun x => ∑ k, f k x) = ∑ k, law.expect (f k) := by
  unfold FinDist.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem expect_mul_right (law : FinDist Ω) (f : Ω → ℝ) (a : ℝ) :
    (law.expect fun x => f x * a) = law.expect f * a := by
  simp only [FinDist.expect, Finset.sum_mul, mul_assoc]

private theorem expect_mul_left (law : FinDist Ω) (f : Ω → ℝ) (a : ℝ) :
    (law.expect fun x => a * f x) = a * law.expect f := by
  simpa only [mul_comm a] using expect_mul_right law f a

/-- Independence gives the squared norm of the expected difference as the mean pair score. -/
theorem pair_score_mean (law : FinDist Ω) (estimate : Ω → K → ℝ) :
    pairExpectation law (pairScore estimate) =
      ∑ k, (law.expect fun x => estimate x k) ^ 2 := by
  unfold pairExpectation pairScore
  simp_rw [expect_sum, expect_mul_left, expect_mul_right, pow_two]

/-- The second moment of a repeated pair score uses the squared coordinate second moments. -/
theorem pair_score_second_moment (law : FinDist Ω) (estimate : Ω → K → ℝ) :
    pairExpectation law (fun x y => pairScore estimate x y ^ 2) =
      ∑ k : K × K, (law.expect fun x => estimate x k.1 * estimate x k.2) ^ 2 := by
  let features (x : Ω) (k : K × K) := estimate x k.1 * estimate x k.2
  have h x y : pairScore estimate x y ^ 2 = pairScore features x y := by
    simp only [pairScore, features, pow_two, Finset.sum_mul, Finset.mul_sum,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h]
  exact pair_score_mean law features

end Qatlib.Papers.StateTesting26
