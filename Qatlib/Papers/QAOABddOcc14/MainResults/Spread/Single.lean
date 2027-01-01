/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Boost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A single good angle for all sufficiently large equation counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {r : ℕ}

/-- A surplus of two expected hits over the threshold suffices at the
unmodified sample count. -/
theorem high_single (hm : 2 ≤ A.numEquations) (i : Fin (order D + 1))
    (hi : target D A.numEquations + 2 ≤ (clauses A).mean (point i).1 (point i).2) :
    1 - 1/(A.numEquations:ℝ) ≤ single A D i := by
  have hp : 0 < (A.numEquations:ℝ) := by exact_mod_cast (show 0 < A.numEquations by omega)
  have h := Sampling.success (clauses A) (point i).1 (point i).2 (by norm_num : (0:ℝ) < 2)
    hp (r := shots A.numEquations) (by rw [count]; exact (shots_bound hm).2)
  refine h.trans ?_
  unfold single probEvent
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.monotone_filter_right
    intro ω _ hω
    obtain ⟨j,hj⟩ := hω
    exact ⟨j,(le_sub_iff_add_le.mpr hi).trans hj⟩
  · intro ω _ _
    exact Finset.prod_nonneg fun _ _ =>
      (Sampling.law (clauses A) (point i).1 (point i).2).nonneg _

/-- With m at least 16,384 there is a single row that meets (45) both in
expectation and with the page 9 confidence, for every valid D above the
uniform threshold. No relation between m and D is assumed. -/
theorem one_setting (hb : A.BoundedOccurrence D) (hd : 0 < D) (hx : 10^9 ≤ Real.log D)
    (hm : 16384 ≤ A.numEquations) :
    ∃ i : Fin (order D + 1),
      target D A.numEquations ≤ (clauses A).mean (point i).1 (point i).2 ∧
      1 - 1/(A.numEquations:ℝ) ≤ single A D i := by
  obtain ⟨i,hi,he⟩ := equation44 hb hd hx
  let j : Fin (order D + 1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have h : target D A.numEquations + slack D A.numEquations ≤
      (clauses A).mean (point j).1 (point j).2 := he
  have hl : 0 < Real.log D := by linarith only [hx]
  have hs : 0 ≤ slack D A.numEquations := by unfold slack; positivity
  refine ⟨j,(le_add_of_nonneg_right hs).trans h,?_⟩
  rcases lt_or_ge (slack D A.numEquations) 2 with h₂|h₂
  · exact low_single hd hx hm h₂ j
  · exact high_single (by omega) j ((add_le_add_right h₂ _).trans h)

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
