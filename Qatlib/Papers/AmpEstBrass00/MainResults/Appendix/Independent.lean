/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Averages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expectation and event products for independent estimation calls
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem average_pair (p : FinDist X) (q : FinDist Y) (f : X × Y → ℝ) :
    (p.independentPair q).expect f = p.expect (fun x => q.expect (fun y => f (x,y))) := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  simp only [FinDist.independentPair_prob, mul_sum, mul_assoc]

theorem average_product (p : FinDist X) (q : FinDist Y) (f : X → ℝ) (g : Y → ℝ) :
    (p.independentPair q).expect (fun z => f z.1 * g z.2) = p.expect f * q.expect g := by
  rw [average_pair]
  simp only [scale_average]
  simp only [FinDist.expect, sum_mul, mul_assoc]

theorem left_average (p : FinDist X) (q : FinDist Y) (f : X → ℝ) :
    (p.independentPair q).expect (fun z => f z.1) = p.expect f := by
  rw [average_pair]
  simp only [fixed_average]

theorem right_average (p : FinDist X) (q : FinDist Y) (f : Y → ℝ) :
    (p.independentPair q).expect (fun z => f z.2) = q.expect f := by
  rw [average_pair]
  exact fixed_average p (q.expect f)

theorem independent_event (p : FinDist X) (q : FinDist Y) (E : X → Prop) (F : Y → Prop) :
    chance (p.independentPair q) (fun z => E z.1 ∧ F z.2) = chance p E * chance q F := by
  rw [← of_indicator, ← of_indicator, ← of_indicator, ← average_product]
  congr 1
  funext z
  by_cases h : E z.1 <;> simp [h]

theorem both_lower (p : FinDist X) (q : FinDist Y) {E : X → Prop} {F : Y → Prop}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a ≤ chance p E) (hf : b ≤ chance q F) :
    a * b ≤ chance (p.independentPair q) (fun z => E z.1 ∧ F z.2) := by
  rw [independent_event]
  exact mul_le_mul he hf hb (ha.trans he)

/-- Failure of both independent records requires simultaneous misses. -/
theorem one_of_two (p : FinDist X) (E : X → Prop) :
    chance (p.independentPair p) (fun z => E z.1 ∨ E z.2) =
      1 - (1 - chance p E)^2 := by
  have he := exclude (p.independentPair p) (fun z => E z.1 ∨ E z.2)
  have h := independent_event p p (fun i => ¬ E i) (fun i => ¬ E i)
  rw [exclude] at h
  simp only [not_or] at he
  rw [h] at he
  rw [sq]
  linarith only [he]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
