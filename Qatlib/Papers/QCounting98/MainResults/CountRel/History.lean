/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Program
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Independent

@[expose] public section

/-!
# Finite measured histories of the unbounded relative-count loop
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

/-- All pilot readings strictly before a given stage, with their own dyadic clock sizes. -/
abbrev History (N i : ℕ) :=
  (k : Fin i) → Fin (2 * pairs N + 1) → Fin (grid k.val)

/-- Product law of the actual Count measurements on each of these earlier clocks. -/
def historyLaw (U : Preparation N) (F : Fin N → Bool) (i : ℕ) : FinDist (History N i) where
  prob ω := ∏ k : Fin i, (pilots U F k.val).prob (ω k)
  nonneg ω := prod_nonneg (fun _ _ => (pilots U F _).nonneg _)
  sum_one := by
    rw [← Fintype.prod_sum (fun k : Fin i => (pilots U F k.val).prob)]
    exact prod_eq_one fun k _ => (pilots U F k.val).sum_one

/-- A history reaches the current precision when no preceding median crossed one. -/
def continued {i : ℕ} (ω : History N i) : Prop := ∀ k, ¬ fires (pairs N) (ω k)

/-- Summing all histories that continue yields the product used in the analysis. -/
theorem history_reach (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    chance (historyLaw U F i) continued = reach U F i := by
  have he (k : Fin i) :
      (∑ v, if ¬ fires (pairs N) v then (pilots U F k.val).prob v else 0) =
        1 - fire U F k.val := by
    rw [fire, ← exclude, chance, sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases h : fires (pairs N) v <;> simp only [h, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false]
  have hh := prod_congr (s₁ := (univ : Finset (Fin i))) rfl (fun k _ => he k)
  rw [Fintype.prod_sum, Fin.prod_univ_eq_prod_range
    (fun k => 1 - fire U F k) i] at hh
  simp only [Fintype.prod_ite_zero] at hh
  rw [chance, sum_filter]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro ω _
  by_cases h : continued ω
  · rw [ite_eq_left h, ite_eq_left (show ∀ k, ¬ fires (pairs N) (ω k) from h)]
    rfl
  rw [ite_eq_right h, ite_eq_right (show ¬ ∀ k, ¬ fires (pairs N) (ω k) from h)]

/-- A full record through the first stop at `i`, including the independent last reading. -/
def record (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (i : ℕ) :
    FinDist ((History N i × (Fin (2 * pairs N + 1) → Fin (grid i))) × Fin (c * grid i)) :=
  ((historyLaw U F i).independentPair (pilots U F i)).independentPair (sample (V i) U F)

/-- Summing the exact first-stop records with a specified numerical output gives the
branch mass. The predicate uses no true count, amplitude or oracle outside a measured word. -/
theorem record_branch (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (E : ℝ → Prop) (i : ℕ) :
    chance (record V U F i) (fun ω =>
      (continued ω.1.1 ∧ fires (pairs N) ω.1.2) ∧ E (result N ω.2)) =
      branch V U F E i := by
  rw [record, independent_event ((historyLaw U F i).independentPair (pilots U F i))
    (sample (V i) U F)
    (fun w => continued w.1 ∧ fires (pairs N) w.2) (fun z => E (result N z)),
    independent_event (historyLaw U F i) (pilots U F i) continued (fires (pairs N)), history_reach]
  rfl

end Qatlib.Papers.QCounting98.MainResults.CountRel
