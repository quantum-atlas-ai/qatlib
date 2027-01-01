/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Response
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite differences indexed by the active physical terms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSeries

open Finset

variable {J : Type} [DecidableEq J] {S T : Finset J} {i : J}
  {f g : Finset J → ℂ}

/-- The sign of one subset in the Boolean lattice inversion formula. -/
def sign (S T : Finset J) : ℂ := (-1 : ℂ)^(S.card+T.card)

/-- Coefficients for functions on subsets. A physical label can control
several distinct occurrences in an ordered product. -/
def coeff (f : Finset J → ℂ) (S : Finset J) : ℂ :=
  ∑ T ∈ S.powerset, sign S T * f T

omit [DecidableEq J] in
theorem coeff_empty (f : Finset J → ℂ) : coeff f ∅ = f ∅ := by simp [coeff,sign]

theorem coeff_insert (hi : i ∉ S) (f : Finset J → ℂ) :
    coeff f (insert i S) = coeff (fun T => f (insert i T)) S - coeff f S := by
  rw [coeff,sum_powerset_insert hi,add_comm,coeff,coeff,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have h : i ∉ T := notMem_mono (mem_powerset.mp hT) hi
  rw [sign,sign,sign,card_insert_of_notMem hi,card_insert_of_notMem h]
  simp only [pow_add,pow_one]
  ring

theorem recover (f : Finset J → ℂ) (S : Finset J) :
    ∑ T ∈ S.powerset, coeff f T = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [coeff_empty]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,← sum_add_distrib]
    refine Eq.trans ?_ (ih (fun T => f (insert i T)))
    refine sum_congr rfl fun T hT => ?_
    rw [coeff_insert (notMem_mono (mem_powerset.mp hT) hi),add_comm,sub_add_cancel]

omit [DecidableEq J] in
theorem coeff_add (f g : Finset J → ℂ) (S : Finset J) :
    coeff (f + g) S = coeff f S + coeff g S := by
  simp only [coeff,Pi.add_apply,mul_add,sum_add_distrib]

omit [DecidableEq J] in
theorem coeff_neg (f : Finset J → ℂ) (S : Finset J) :
    coeff (-f) S = -coeff f S := by simp [coeff]

theorem ignored (h : ∀ B ⊆ S, f (insert i B) = f B) (hi : i ∈ S) : coeff f S = 0 := by
  conv_lhs => rw [←insert_erase hi,coeff_insert (notMem_erase _ _)]
  exact sub_eq_zero.mpr (sum_congr rfl fun B hB => by
    dsimp only
    rw [h B ((mem_powerset.mp hB).trans (erase_subset _ _))])

end Qatlib.Papers.QImagTime19.MainResults.SupportSeries
