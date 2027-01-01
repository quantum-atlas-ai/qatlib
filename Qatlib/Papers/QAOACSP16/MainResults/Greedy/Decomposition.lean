/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Choice

@[expose] public section

/-!
# Exact expected score after one simultaneous greedy update

Inactive clauses contribute their uniform baseline in expectation.
For each active group the centered midpoint also averages to zero.
The remaining term is its absolute derivative sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (ht : F.Typical) (r x : V → Bool)
include ht

/-- The centered version of (6.6) holds conditional on the
partition and the initial assignment. -/
theorem inactive (i : Fin F.m) (hi : ∀ j, i ∉ active F.scope r j) :
    F.instanceLaw.expect (improvement F r x i) = 0 :=
  fresh (fun _ => F.law) (fun y p => (F.pred i p).val y - constraintMean (F.pred i p))
    (unaffected F r x i hi) (Finset.notMem_erase _ _) (ht i)

/-- Assign each expected improvement to its greedy site, with
zero on the right in case the clause is inactive. -/
theorem assign (i : Fin F.m) :
    F.instanceLaw.expect (improvement F r x i) =
      ∑ j, if i ∈ active F.scope r j then F.instanceLaw.expect (improvement F r x i) else 0 := by
  by_cases he : ∃ j, i ∈ active F.scope r j
  · obtain ⟨j,hj⟩ := he
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),ite_eq_left hj]
    intro t _ htj
    exact ite_eq_right (fun hi => htj (only_site F.scope hi hj))
  · push Not at he
    rw [inactive F ht r x i he]
    simp

/-- Expected contribution of one group at a prescribed setting
of the frozen variables. -/
theorem group_average (j : V) :
    (∑ i ∈ active F.scope r j, F.instanceLaw.expect (improvement F r x i)) =
      F.instanceLaw.expect (fun ω => |response F r x j ω|) := by
  rw [← Avg.collect,funext (group F r x j),Avg.add,
    Avg.collect F.instanceLaw (active F.scope r j) (fun i ω => offset (F.pred i (ω i)) j x)]
  have hz (i : Fin F.m) :
      F.instanceLaw.expect (fun ω => offset (F.pred i (ω i)) j x) = 0 := by
    rw [CSPFamily.instanceLaw,independentSampleLaw_expect_coord _ i
      (fun p => offset (F.pred i p) j x)]
    exact offset_centered j F.law (F.pred i) (ht i) x
  rw [Finset.sum_eq_zero fun i _ => hz i,zero_add]

/-- Complete expectation identity for the corrected greedy rule. -/
theorem decomposition :
    F.instanceLaw.expect (score F r x) =
      ∑ j, F.instanceLaw.expect (fun ω => |response F r x j ω|) := by
  rw [funext (score_sum F r x),Avg.collect,
    Finset.sum_congr rfl (fun i _ => assign F ht r x i),Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,group_average F ht]

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
