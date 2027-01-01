/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Clauses
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent measurements on repeated preparations

Section II, page 6 of arXiv:1411.4028v1. Use the library record law
on strings, not a tail bound assumed for an abstract estimator.
Allow any positive additive slack instead of fixing it to one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

namespace Sampling

variable (C : Clauses V I) (β γ : Fin p → ℝ)

/-- The computational basis distribution of one execution. -/
def law : FinDist (V → Bool) where
  prob := probability β γ C.cost
  nonneg := probability_nonneg β γ C.cost
  sum_one := probability_total β γ C.cost

/-- Equation (7) is the mean of the actual single-shot score. -/
theorem law_mean : (law C β γ).expect C.cost = C.mean β γ := rfl

/-- An explicit upper bound on the mass of strings missing the target.
A string with score exactly at the threshold counts as a success. -/
theorem miss_mass {δ : ℝ} (hδ : 0 < δ) :
    (∑ x with C.cost x < C.mean β γ - δ, (law C β γ).prob x) ≤
      1 - δ / (Fintype.card I + δ) := by
  let m : ℝ := Fintype.card I
  let F := C.mean β γ
  let w := (law C β γ).prob
  have point (x) : w x * C.cost x +
      (m + δ) * (if C.cost x < F - δ then w x else 0) ≤ w x * (m + F) := by
    have hx : 0 ≤ w x := (law C β γ).nonneg x
    have ht : C.cost x ≤ m := (C.cost_range x).2
    have hf : 0 ≤ F := (C.mean_range β γ).1
    split
    · next h =>
      linarith only [mul_le_mul_of_nonneg_left h.le hx]
    · rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right hf)) hx
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  have he : ∑ x, w x * C.cost x = F := rfl
  have ht : ∑ x, w x = 1 := (law C β γ).sum_one
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ht,he,one_mul] at h
  have hp : 0 < m + δ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hδ
  rw [Finset.sum_filter]
  change _ ≤ 1 - δ / (m + δ)
  rw [le_sub_comm,div_le_iff₀ hp]
  change δ ≤ (1 - ∑ x, if C.cost x < F - δ then w x else 0) * (m + δ)
  linarith only [h]

/-- The probability that every one of the independently drawn strings
misses the target decays exponentially at the displayed rate. -/
theorem miss_after (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (law C β γ).probEvent (fun ω : Fin r → V → Bool =>
      ∀ i, C.cost (ω i) < C.mean β γ - δ) ≤
      Real.exp (-(r:ℝ) * (δ / (Fintype.card I + δ))) := by
  rw [FiniteLikelihood.all_samples_mass _ r (fun x => C.cost x < C.mean β γ - δ),
    neg_mul,← mul_neg,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => (law C β γ).nonneg x)
  exact (miss_mass C β γ hδ).trans (by
    rw [sub_eq_neg_add]
    exact Real.add_one_le_exp _)

end Sampling

end Qatlib.Papers.QAOAOrig14.MainResults
