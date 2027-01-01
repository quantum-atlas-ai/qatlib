/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Expansion
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sampling a threshold below the measured mean

The readout score need not be the preparation Hamiltonian.
The bound also works for signed objectives provided the required
threshold is nonnegative and scores have a finite upper bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Trial

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Distribution on strings for a single execution of the exact
one-layer circuit at the given diagonal preparation cost. -/
def shots (c : (V → Bool) → ℝ) (β γ : ℝ) : FinDist (V → Bool) where
  prob := Readout.law c β γ
  nonneg := Readout.nonneg c β γ
  sum_one := Readout.total c β γ

variable {X : Type} [Fintype X] (L : FinDist X) (f : X → ℝ)
variable {t B a : ℝ}

/-- A margin of a times the score cap above the nonnegative target
implies a single-shot success probability of at least a. -/
theorem miss (ht : 0 ≤ t) (hB : 0 < B) (hf : ∀ x, f x ≤ B)
    (hm : t + a*B ≤ L.expect f) :
    (∑ x with f x < t, L.prob x) ≤ 1-a := by
  have h (x : X) : L.prob x * f x + B * (if f x < t then L.prob x else 0) ≤
      L.prob x * (t+B) := by
    split
    · next hx =>
      linarith only [mul_le_mul_of_nonneg_left hx.le (L.nonneg x)]
    · rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left ((hf x).trans (le_add_of_nonneg_left ht)) (L.nonneg x)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,L.sum_one,one_mul] at hs
  unfold FinDist.expect at hm
  rw [Finset.sum_filter]
  apply le_of_mul_le_mul_left _ hB
  linarith only [hs,hm]

variable {r : ℕ}

/-- Bound the probability of never reaching the specified score
in a list of independent executions. -/
theorem repeated (ht : 0 ≤ t) (hB : 0 < B) (hf : ∀ x, f x ≤ B)
    (hm : t + a*B ≤ L.expect f) :
    L.probEvent (fun y : Fin r → X => ∀ i, f (y i) < t) ≤
      Real.exp (-(r:ℝ)*a) := by
  rw [FiniteLikelihood.all_samples_mass _ _ (fun x => f x < t),
    neg_mul,← mul_neg,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => L.nonneg x)
  exact (miss L f ht hB hf hm).trans (by rw [sub_eq_neg_add];exact Real.add_one_le_exp _)

/-- A supplied selector that returns a highest scoring observation
inherits the success probability of the entire record. -/
theorem selected (ht : 0 ≤ t) (hB : 0 < B) (hf : ∀ x, f x ≤ B)
    (hm : t + a*B ≤ L.expect f) (pick : (Fin r → X) → X)
    (hp : ∀ y i, f (y i) ≤ f (pick y)) :
    1 - Real.exp (-(r:ℝ)*a) ≤ L.probEvent (fun y => t ≤ f (pick y)) := by
  classical
  let s (y : Fin r → X) := t ≤ f (pick y)
  let q (y : Fin r → X) := ∀ i, f (y i) < t
  have h : 1 ≤ L.probEvent s + L.probEvent q := by
    rw [FinDist.probEvent,FinDist.probEvent,Finset.sum_filter,Finset.sum_filter,
      ← Finset.sum_add_distrib,← L.sum_probOf r]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hs : s y
    · rw [ite_eq_left hs]
      apply le_add_of_nonneg_right
      split
      · exact Finset.prod_nonneg fun _ _ => L.nonneg _
      · exact le_rfl
    · have hq : q y := fun i => (hp y i).trans_lt (lt_of_not_ge hs)
      rw [ite_eq_right hs,ite_eq_left hq,zero_add]
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (repeated L f ht hB hf hm) _))

/-- Logarithmic dependence on the inverse conditional failure target. -/
theorem confidence {s : ℝ} (hs : 0 < s) (ha : 0 < a) (hr : Real.log s / a ≤ r) :
    1-1/s ≤ 1-Real.exp (-(r:ℝ)*a) := by
  apply sub_le_sub_left
  rw [neg_mul,Real.exp_neg,one_div]
  exact (inv_anti₀ hs ((Real.log_le_iff_le_exp hs).mp ((div_le_iff₀ ha).mp hr)))

end Qatlib.Papers.QAOACSP16.MainResults.Trial
