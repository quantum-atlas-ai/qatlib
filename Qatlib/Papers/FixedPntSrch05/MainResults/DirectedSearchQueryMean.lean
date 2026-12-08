/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.AverageQueries
public import Qatlib.Papers.FixedPntSrch05.MainResults.DirectedSearchEarlyStop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Expected query count in measured directed search

[Tulsi et al., Equation (9)](https://arxiv.org/pdf/quant-ph/0505007v1)
weight each observed stopping branch by the number of oracle calls.
The final flag-zero branch carries the remaining probability at the
cutoff. The closed form follows from the physical branch probabilities.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.FixedPntSrch05.MainResults

/-- The probability of observing the specified second-ancilla flag
on the unnormalized real branch of the source register. -/
noncomputable def directedFlagMass {I : Type} [Fintype I] [DecidableEq I] (tag : I)
    (ψ : I → ℝ) (b : Bool) : ℝ :=
  ∑ i, Complex.normSq
    (ApplyGate (directedFlagOracle tag) (directedFlagInput (fun j => (ψ j : ℂ))) (i,b))

/-- The terminal flag-zero probability at the query after k prior continuations. -/
theorem directed_terminal_flag_mass {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b ε : ℝ) (k : ℕ) (hb : b ≠ 0)
    (hunit : ∑ i, ψ i ^ 2 = 1) (hmark : (ψ tag)^2 = (1-ε)/2)
    (hbias : b^2 = (1+ε)/2) :
    directedFlagMass tag (((registerContinue ψ tag)^[k]) ψ) false =
      ((1+ε)/2)*(ε^2)^k := by
  have hrem : b^2 = 1 - (ψ tag)^2 := by rw [hbias, hmark]; ring
  have hcoef : 2*b^2-1 = ε := by rw [hbias]; ring
  have hoff : (∑ i, if i = tag then 0 else ψ i ^ 2) = b^2 := by
    calc
      (∑ i, if i = tag then 0 else ψ i ^ 2) =
          ∑ i, (ψ i ^ 2 - if i = tag then ψ i ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = tag <;> simp [h]
      _ = b^2 := by
        rw [Finset.sum_sub_distrib, hunit, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hrem]
  unfold directedFlagMass
  rw [register_continue_iterate ψ tag b k hb hunit hrem]
  simp_rw [(directed_flag_output tag _ _).1]
  let y := (((continueSearch (ψ tag) b)^[k]) ![ψ tag,b]) 1
  calc
    _ = (y^2/b^2)*(∑ i, if i = tag then 0 else ψ i ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = tag
      · simp [hi]
      · simp [searchPlaneLift, hi, Complex.normSq_ofReal, y]
        ring
    _ = y^2 := by rw [hoff]; field_simp
    _ = _ := by
      dsimp [y]
      rw [continued_branch_amplitude_iterate, hcoef, mul_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm 2 k, hbias]

/-- Weight each terminal record by its actual number of oracle calls.
At the last query either flag outcome incurs the same charge. -/
noncomputable def directedQueryMean {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (n : ℕ) : ℝ :=
  directedFlagMass tag ψ true +
  (∑ k ∈ Finset.range n, ((k : ℝ)+2) *
    directedFlagMass tag (((registerContinue ψ tag)^[k+1]) ψ) true) +
  ((n : ℝ)+1) * directedFlagMass tag (((registerContinue ψ tag)^[n]) ψ) false

/-- The expectation of the actual measured query count is the exact Eq. (9)
closed form. Here the total query cutoff is n+1. -/
theorem directed_query_mean_actual {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b ε : ℝ) (n : ℕ)
    (hb : b ≠ 0) (hunit : ∑ i, ψ i ^ 2 = 1)
    (hmark : (ψ tag)^2 = (1-ε)/2) (hbias : b^2 = (1+ε)/2)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    directedQueryMean ψ tag n = 1 + (1 - (ε^2)^n)/(2*(1-ε)) := by
  have hfirst : directedFlagMass tag ψ true = (1-ε)/2 := directed_first_stop_mass ψ tag ε hmark
  have hlater (k : ℕ) :
      directedFlagMass tag (((registerContinue ψ tag)^[k+1]) ψ) true =
        ((1+ε)/2)*(1-ε^2)*(ε^2)^k := by
    rw [← pow_mul]
    exact directed_later_stop_mass ψ tag b ε k hb hunit hmark hbias
  have hs :
      (∑ k ∈ Finset.range n, ((k : ℝ)+2)*(((1+ε)/2)*(1-ε^2)*(ε^2)^k)) =
      ((1+ε)/2)*(1-ε^2)*(∑ k ∈ Finset.range n, ((k : ℝ)+2)*(ε^2)^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [directedQueryMean, hfirst, directed_terminal_flag_mass ψ tag b ε n hb hunit hmark hbias]
  simp_rw [hlater]
  rw [hs, ← Qatlib.Papers.FixedPntSrch05.MainResults.AverageQueries.avgQueriesN_eq ε hε0 hε1 n,
    Qatlib.Papers.FixedPntSrch05.MainResults.AverageQueries.avgQueriesN]
  ring

end Qatlib.Papers.FixedPntSrch05.MainResults
