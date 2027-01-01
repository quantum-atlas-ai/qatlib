/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CacheArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unique falsifying restriction and the polarity of a clause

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

/-- Variables appearing with a negation sign. -/
def negatives (c : Finset (Literal n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i,false) ∈ c

/-- Consistency excludes simultaneous positive and negative literals on any variable. -/
def consistent (c : Finset (Literal n)) : Prop :=
  ∀ i ∈ negatives c, (i,true) ∉ c

/-- On the variables of a clause there is at most one violating assignment.
Both polarities of any one variable make even that assignment impossible. -/
theorem falsifying {c : Finset (Literal n)} {I : Finset (Fin n)}
    (hI : I ⊆ clauseVars c) :
    clauseSat c I = false ↔ consistent c ∧ I = negatives c := by
  simp only [clauseSat, decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h
    have ineg : negatives c ⊆ I := by
      intro i hi
      by_contra ho
      exact h (i,false) (Finset.mem_filter.mp hi).2 (by simp [literalTrue,ho])
    refine ⟨fun i hi hh => h (i,true) hh (by simp [literalTrue,ineg hi]),
      Finset.Subset.antisymm ?_ ineg⟩
    intro i hi
    obtain ⟨⟨j,b⟩,hc,rfl⟩ := Finset.mem_image.mp (hI hi)
    cases b
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    · exact False.elim (h (j,true) hc (by simpa [literalTrue] using hi))
  · rintro ⟨hc,rfl⟩ ⟨i,b⟩ hi
    cases b
    · simp [literalTrue,negatives,hi]
    · have hn : i ∉ negatives c := fun h => hc i h hi
      simp [literalTrue,hn]

/-- An unobserved variable in a finite difference makes its two halves cancel. -/
theorem outside {g : Finset (Fin n) → ℤ} {T S : Finset (Fin n)}
    (hg : ∀ I, g I = g (I ∩ T)) (h : ¬ S ⊆ T) : mobius g S = 0 := by
  obtain ⟨a,ha,ht⟩ := Finset.not_subset.mp h
  obtain ⟨R,rfl,hr⟩ : ∃ R, S = insert a R ∧ a ∉ R :=
    ⟨S.erase a,(Finset.insert_erase ha).symm,Finset.notMem_erase a S⟩
  rw [mobius, Finset.sum_powerset_insert hr, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun U hu => ?_
  have hU := Finset.mem_powerset.mp hu
  have hcard := Finset.card_le_card hU
  have hai : a ∉ U := fun hi => hr (hU hi)
  have he : (insert a U) ∩ T = U ∩ T := by
    ext i
    by_cases hi : i = a
    · simp [hi,ht]
    · simp [hi]
  have hgu : g (insert a U) = g U := by rw [hg (insert a U), he, ← hg U]
  rw [hgu,Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hai,
    show R.card + 1 - U.card = R.card + 1 - (U.card + 1) + 1 by omega,pow_succ]
  ring

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
