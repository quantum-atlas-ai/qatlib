/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Row
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The residual response at a nonempty frequency has a small mean

Taking the independent input average first leaves a product of expected
phases. Its constant approximation has no nonempty Walsh frequency,
including for centered laws that need not be symmetric.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout PredicateFour.Typicality PredicateFour.CSPModel Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m k D : ℕ}
variable (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) (ω : Fin m → P)

/-- The real part commutes with the complete finite expectation. -/
theorem real_mean {X : Type} [Fintype X] (L : FinDist X) (f : X → ℂ) :
    L.expect (fun x => (f x).re) = (mean L f).re := by
  simp only [FinDist.expect,mean,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable [DecidableEq P]

/-- Independent marginals factor on every finite subset. -/
theorem plane_mean (x : V → Bool) :
    mean A.samples (fun y => plane A γ I y x) = A.cloud γ I x := by
  let f (j : Fin m) (a : P) := if j ∈ I then A.turn j γ x a else 1
  have eq (y : Fin m → P) : plane A γ I y x = ∏ j, f j (y j) := by
    simp only [f, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, plane]
  rw [funext eq, Drive.samples, mean_product A.law f]
  have e (j : Fin m) :
      mean (A.law j) (f j) = if j ∈ I then mean (A.law j) (A.turn j γ x) else 1 := by
    by_cases hj : j ∈ I <;> simp [f,hj,mean_const]
  simp only [e, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Drive.cloud]

variable [Fintype V] [DecidableEq V]

omit [DecidableEq P] in
/-- A nonempty Walsh character has zero uniform mean. -/
theorem zero_frequency {S : Finset V} (hs : S.Nonempty) :
    uniformCube.expect (charFun S) = 0 := by
  have h := Walsh.orthogonal S ∅
  rw [ite_eq_right hs.ne_empty, Walsh.empty] at h
  rwa [Partition.normalized]

/-- Expected response after the coefficient was deleted. -/
theorem response_average (S : Finset V) (z : ℂ) :
    A.samples.expect (fun y => response A γ I y S z) =
      uniformCube.expect (fun x => charFun S x * (z * A.cloud γ I x).re) := by
  unfold response
  rw [Avg.swap A.samples uniformCube
    (fun y x => charFun S x * (z * plane A γ I y x).re)]
  apply congrArg uniformCube.expect
  funext x
  rw [Avg.mul, real_mean A.samples (fun y => z * plane A γ I y x),
    mean_mul, plane_mean]

/-- The absolute input bias of an unmarked branch has a cubic factor. -/
theorem average_small (ha : A.bounded) (hc : A.centered) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {S : Finset V} (hs : S.Nonempty) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |A.samples.expect (fun y => response A γ I y S z)| ≤ I.card * γ^3 := by
  let b := (z * (Estimate.attenuation A γ I : ℂ)).re
  have ez : uniformCube.expect (fun x => b * charFun S x) = 0 := by
    rw [Avg.mul,zero_frequency hs,mul_zero]
  rw [response_average,← sub_zero (uniformCube.expect _), ← ez, ← Avg.sub]
  apply abs_average
  intro x
  rw [mul_comm b, ← mul_sub, abs_mul, Walsh.abs_char, one_mul]
  unfold b
  rw [← Complex.sub_re, ← mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans
    (Estimate.cloud_error ha hc hγ hg I x)

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
