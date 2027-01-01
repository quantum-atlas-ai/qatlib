/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Normalize
public import Qatlib.Papers.OrderedInsert99.MainResults.Obstruction.Seven
public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Cosines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equivalence with invariant phases and exact two- and three-query results
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}


variable [NeZero n]

theorem zero_endpoint (n : ℕ) [NeZero n]
    (hn : ∑ i, Complex.normSq (tiDirichletVec n i) = 1)
    (h₀ : 1 ≤ Complex.normSq (tiDirichletVec n 0)) :
    tiDirichletVec n = unitVector n := by
  obtain ⟨hu, hh⟩ := concentrated _ hn h₀
  have h : n = 1 := by
    simpa [tiDirichletVec, abs_of_nonneg (Real.sqrt_nonneg _)] using hu
  ext i : 1
  by_cases hi : i.val = 0
  · simpa [unitVector, hi, tiDirichletVec] using h
  · have he : i ≠ 0 := fun e => hi (by rw [e]; rfl)
    rw [hh i he, unitVector, ite_eq_right hi]

theorem from_program (h : tiPolyConditions n k 0) : History n k := by
  obtain ⟨a, h₀, hn, hi, hk, he⟩ := h
  rw [sub_zero] at hk
  by_cases hzero : k = 0
  · subst k
    rw [h₀] at hi hk
    exact ⟨fun _ => tiDirichletVec n, rfl, zero_endpoint n hi hk, fun t ht => by omega⟩
  have hlast := flat (a k) (hn k (mem_Icc.mpr ⟨by omega, le_rfl⟩)) hk
  refine ⟨fun t => if t = k then unitVector n else a t, by simp [Ne.symm hzero, h₀],
    by simp, ?_⟩
  intro t ht z hz
  have hm := he (t+1) (mem_Icc.mpr ⟨by omega,ht⟩) z hz
  simp only [Nat.add_sub_cancel] at hm
  simp only [ite_eq_right ht.ne]
  split
  next htk =>
    rw [eval_one, norm_one, ← hm, htk, hlast]
  next => exact hm

theorem program_iff (n k : ℕ) [NeZero n] :
    ExactInvariantAlgorithm n k ↔ exactTIProgram n k :=
  (history_iff n k).trans ((show History n k ↔ tiPolyConditions n k 0 from
    ⟨to_program, from_program⟩).trans (laurent_iff_exact_polynomial n k).symm)

/-- The sharp two-query result holds for the original momentum recurrence. -/
theorem two_queries (n : ℕ) [NeZero n] : ExactInvariantAlgorithm n 2 ↔ n ≤ 6 :=
  (program_iff n 2).trans (Obstruction.cutoff n)

/-- Exactly the two half-circle inequalities characterize three queries. -/
theorem three_queries (n : ℕ) [NeZero n] :
    ExactInvariantAlgorithm n 3 ↔ ∃ a, Circle.feasible n a :=
  (program_iff n 3).trans (Circle.pair_iff n)

theorem fifty_two : ExactInvariantAlgorithm 52 3 :=
  (three_queries 52).mpr Circle.fifty_two

theorem six : ExactInvariantAlgorithm 6 2 := (two_queries 6).mpr le_rfl

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
