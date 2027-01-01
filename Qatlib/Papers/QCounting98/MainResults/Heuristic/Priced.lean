/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Weights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Theorem 4 with an input-dependent price for each primitive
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

/-- If the sum of the six operation prices is at most `C` times one trial,
the quantum expectation is at most `401 C √(E[g] T)`, including the last
heuristic computation. The trial mean `T` is identified by `charged_trials`. -/
theorem priced (D : PMF (X → Bool)) (G : (X → Bool) → R → X)
    (h : ∀ F ∈ D.support, 0 < (goodSeeds F G).card)
    (g : (X → Bool) → ℝ) (hg : ∀ F, 0 ≤ g F)
    (w : (X → Bool) → Prices) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ F ∈ D.support, (priceSum (w F) : ℝ) ≤ C * g F) :
    (∑ F, D F * instanceTime Fintype.card_pos F (index G) (w F)) ≤
      ENNReal.ofReal (401 * C * sqrt (meanPrice D g * meanCost D G g)) := by
  let r := fun F => sqrt (ratio F (index G))
  have hr (F) : 0 ≤ r F := Real.sqrt_nonneg _
  have hb (F) : D F * instanceTime Fintype.card_pos F (index G) (w F) ≤
      ENNReal.ofReal (401 * C * ((D F).toReal * g F * r F)) := by
    by_cases hf : F ∈ D.support
    · have hp : 0 < (goodSeeds F (index G)).card := by rw [hits]; exact h F hf
      apply le_trans (mul_le_mul' le_rfl (instance_bound _ F _ _ hp))
      conv_lhs => rw [← ENNReal.ofReal_toReal (D.apply_ne_top F),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (D F).toReal * (401 * (C * g F) * r F) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hw F hf) (by norm_num)) (hr F))
            ENNReal.toReal_nonneg
        _ = _ := by ring
    · rw [PMF.mem_support_iff] at hf
      simp [not_not.mp hf]
  apply le_trans (sum_le_sum (fun F _ => hb F))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun F _ => by
    have h₁ := hg F
    have h₂ := hr F
    positivity),
    ← mul_sum]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (weighted_root D G g hg) (by positivity))

end Qatlib.Papers.QCounting98.MainResults.Heuristic
