/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Seeds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The cost of repeated seed trials when the input determines the price
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Heuristic

open Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

open Finset

/-- Mean cost of a single trial on a random input, with the input drawn once. -/
def meanPrice (D : PMF (X → Bool)) (g : (X → Bool) → ℝ) :=
  ∑ F, (D F).toReal * g F

/-- The cost of repeated trials in a classical implementation which pays
`g F` per trial. Inputs with zero mass contribute zero. -/
def meanCost (D : PMF (X → Bool)) (G : (X → Bool) → R → X) (g : (X → Bool) → ℝ) :=
  ∑ F, ((D F).toReal * g F) * ((Fintype.card R : ℝ) / (goodSeeds F G).card)

/-- Relate this real sum to the extended expectation over the actual trials.
The real ratio on a zero-hit input is used only off the support. -/
theorem charged_trials (D : PMF (X → Bool)) (G : (X → Bool) → R → X)
    (h : ∀ F ∈ D.support, 0 < (goodSeeds F G).card) (g : (X → Bool) → ℝ)
    (hg : ∀ F, 0 ≤ g F) :
    (∑ F, D F * ENNReal.ofReal (g F) * trials Fintype.card_pos F (index G)) =
      ENNReal.ofReal (meanCost D G g) := by
  rw [meanCost, ENNReal.ofReal_sum_of_nonneg (fun F _ => by have := hg F; positivity)]
  refine sum_congr rfl fun F _ => ?_
  by_cases hf : F ∈ D.support
  · rw [trial_mean, ite_eq_right (h F hf).ne',
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hg F)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (D.apply_ne_top F)]
  · rw [PMF.mem_support_iff] at hf
    simp [not_not.mp hf]

omit [Nonempty R] in
/-- Cauchy–Schwarz with weights `Pr(F) g F`, allowing the trial price and
the reciprocal success rate to vary together. -/
theorem weighted_root (D : PMF (X → Bool)) (G : (X → Bool) → R → X)
    (g : (X → Bool) → ℝ) (hg : ∀ F, 0 ≤ g F) :
    (∑ F, ((D F).toReal * g F) * sqrt (ratio F (index G))) ≤
      sqrt (meanPrice D g * meanCost D G g) := by
  let p := fun F => (D F).toReal * g F
  have hp (F) : 0 ≤ p F := mul_nonneg ENNReal.toReal_nonneg (hg F)
  have hq (F) := mul_nonneg (hp F) (ratio_nonneg F (index G))
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (X → Bool))
    (r := fun F => p F * sqrt (ratio F (index G))) (f := p)
    (g := fun F => p F * ratio F (index G)) (fun F _ => hp F) (fun F _ => hq F)
    (fun F _ => le_of_eq (by rw [mul_pow, Real.sq_sqrt (ratio_nonneg _ _)]; ring))
  have hs : (∑ F, p F * ratio F (index G)) = meanCost D G g := by
    simp only [meanCost, p, ratio, hits]
  rw [hs] at hh
  have hn : 0 ≤ meanPrice D g * meanCost D G g := by
    rw [← hs]
    exact mul_nonneg (sum_nonneg (fun F _ => hp F)) (sum_nonneg (fun F _ => hq F))
  exact le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt hn).symm) (Real.sqrt_nonneg _)

end Qatlib.Papers.QCounting98.MainResults.Heuristic
