/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite averages for the two independent stages of Appendix A
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Probability of a predicate on one finite record. -/
def chance (p : FinDist X) (E : X → Prop) :=
  ∑ i ∈ univ.filter E, p.prob i

theorem positive_chance (p : FinDist X) (E : X → Prop) : 0 ≤ chance p E :=
  sum_nonneg fun i _ => p.nonneg i

theorem exclude (p : FinDist X) (E : X → Prop) :
    chance p (fun i => ¬ E i) = 1 - chance p E := by
  unfold chance
  apply eq_sub_of_add_eq
  rw [add_comm, sum_filter_add_sum_filter_not]
  exact p.sum_one

theorem subevent (p : FinDist X) {E F : X → Prop} (h : ∀ x, E x → F x) :
    chance p E ≤ chance p F :=
  sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩)
    (fun i _ _ => p.nonneg i)

theorem of_indicator (p : FinDist X) (E : X → Prop) :
    p.expect (fun x => if E x then (1:ℝ) else 0) = chance p E := by
  simp [FinDist.expect, chance, sum_filter, mul_ite]

theorem average_bound (p : FinDist X) {u v : X → ℝ} (h : ∀ x, u x ≤ v x) :
    p.expect u ≤ p.expect v :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg _)

theorem fixed_average (p : FinDist X) (r : ℝ) :
    p.expect (fun _ => r) = r := by
  rw [FinDist.expect, ← sum_mul, p.sum_one, one_mul]

theorem combine (p : FinDist X) (u v : X → ℝ) :
    p.expect (fun x => u x + v x) = p.expect u + p.expect v := by
  simp only [FinDist.expect, mul_add, sum_add_distrib]

theorem scale_average (p : FinDist X) (r : ℝ) (u : X → ℝ) :
    p.expect (fun x => r * u x) = r * p.expect u := by
  simp only [FinDist.expect, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A pointwise conditional guarantee, integrated only over the
selected preliminary outcomes. -/
theorem restrict_lower (p : FinDist X) (E : X → Prop) {f : X → ℝ} {r : ℝ}
    (hn : ∀ x, 0 ≤ f x) (h : ∀ x, E x → r ≤ f x) :
    r * chance p E ≤ p.expect f := by
  rw [← of_indicator, ← scale_average]
  apply average_bound
  intro x
  by_cases hx : E x
  · simpa [hx] using h x hx
  · simpa [hx] using hn x

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
