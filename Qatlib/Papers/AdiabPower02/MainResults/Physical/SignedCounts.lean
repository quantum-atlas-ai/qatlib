/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ClauseSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed counts of clause incidences, with multiplicity

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
variable {n m b : ℕ}


namespace Queries

open Theorem2

open scoped Classical

/-- Contribution to the coefficient indexed by `S`. All negated slots must occur in
`S`. Each additional slot then carries a positive literal and reverses the sign. -/
def signOfClause (c : Finset (Literal n)) (S : Finset (Fin n)) : ℤ :=
  if S ⊆ clauseVars c ∧ consistent c ∧ negatives c ⊆ S then
    (-1 : ℤ) ^ (S.card - (negatives c).card) else 0

/-- A clause contributes exactly its signed incidence, for every width. -/
theorem single_sign (c : Finset (Literal n)) (S : Finset (Fin n)) :
    mobius (fun I => if clauseSat c I then (0 : ℤ) else 1) S = signOfClause c S := by
  by_cases hs : S ⊆ clauseVars c
  · by_cases hn : negatives c ⊆ S
    · rw [mobius, Finset.sum_eq_single_of_mem (negatives c) (Finset.mem_powerset.mpr hn)]
      · have he := falsifying (hn.trans hs)
        cases hb : clauseSat c (negatives c)
        · simp [signOfClause,hs,hn,(he.mp hb).1]
        · have hc : ¬ consistent c := by
            intro hc
            have := he.mpr ⟨hc,rfl⟩
            simp [hb] at this
          simp [signOfClause,hc]
      · intro I hi hne
        have he := falsifying ((Finset.mem_powerset.mp hi).trans hs)
        cases hb : clauseSat c I
        · exact False.elim (hne (he.mp hb).2)
        · simp
    · simp only [signOfClause,hn,and_false,ite_false,mobius]
      refine Finset.sum_eq_zero fun I hi => ?_
      have hu := Finset.mem_powerset.mp hi
      cases hb : clauseSat c I
      · exact False.elim (hn (by rwa [← ((falsifying (hu.trans hs)).mp hb).2]))
      · simp
  · rw [outside (clauseUnsat_local c) hs]
    simp [signOfClause,hs]

/-- The even and odd positive-slot counts, collected over occurrences. -/
def signedCount (Φ : Fin m → Finset (Literal n)) (S : Finset (Fin n)) : ℤ :=
  ((Finset.univ.filter (fun j => signOfClause (Φ j) S = 1)).card : ℤ) -
  ((Finset.univ.filter (fun j => signOfClause (Φ j) S = -1)).card : ℤ)

/-- The full signed count agrees with the finite difference of the cost oracle. -/
theorem counted (Φ : Fin m → Finset (Literal n)) (S : Finset (Fin n)) :
    mobius (violations (fun j => clauseSat (Φ j))) S = signedCount Φ S := by
  unfold violations signedCount
  rw [mobius_sum Finset.univ (fun j I => if clauseSat (Φ j) I then (0:ℤ) else 1)]
  simp only [single_sign, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold signOfClause
  split
  · rcases Nat.even_or_odd (S.card - (negatives (Φ j)).card) with h | h
    · simp [h.neg_one_pow]
    · simp [h.neg_one_pow]
  · simp

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
