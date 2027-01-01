/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Conditional

@[expose] public section

/-!
# The conditional active count estimate (6.17)

Activity of a fixed label only examines the partition on its own
scope. This suffices for the degree bound, without any independence
among active labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Partition

open PredicateFour.CSPModel PredicateFour.Typicality TypicalQaoa.QaoaState
open Greedy Dependence
open Qatlib.Concepts.ProbabilityCore.Concentration

variable {V : Type} [Fintype V] [DecidableEq V] {m k : ℕ}
variable (R : Fin m → Finset V) (j : V)

/-- A conditional active count has degree at most the largest arity. -/
theorem count_degree (hw : ∀ i, (R i).card ≤ k) (T : Finset V) (ht : k < T.card) :
    Walsh.coeff (count R j) T = 0 := by
  let test (i : Fin m) (r : V → Bool) :=
    matchOn (R i) (fun t => decide (t = j)) (Function.update r j true)
  let g (i : Fin m) (r : V → Bool) := if test i r then (1:ℝ) else 0
  have he : count R j = fun r => ∑ i ∈ atVertex R j, g i r := by
    funext r
    simp [g,test,count,active]
    congr 1
    ext i
    simp only [Finset.mem_filter]
  rw [he,Walsh.sum (atVertex R j) g]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨v,hv,hvn⟩ := Finset.not_subset.mp (show ¬ T ⊆ R i from
    fun h => ht.not_ge ((Finset.card_le_card h).trans (hw i)))
  refine Walsh.ignored hv fun r => ?_
  have e (t : V) (ht' : t ∈ R i) :
      Function.update (flipAt v r) j true t = Function.update r j true t := by
    by_cases hj : t = j
    · simp [hj]
    · exact (Function.update_of_ne hj _ _).trans ((Function.update_of_ne
        (by rintro rfl; exact hvn ht') _ _).trans (Function.update_of_ne hj _ _).symm)
  have h : test i (flipAt v r) ↔ test i r := by
    unfold test matchOn
    exact ⟨fun he t ht' => (e t ht').symm.trans (he t ht'),
      fun he t ht' => (e t ht').trans (he t ht')⟩
  simp only [g,h]

/-- A weak event at the conditional mean is valid even for a
deterministic count, for example at an isolated site. -/
theorem equation617 (hw : ∀ i, (R i).card ≤ k) :
    1/4 * Real.exp (-2*k) ≤ eventMass uniformCube
      (fun r => uniformExpect (count R j) ≤ count R j r) :=
  Entropy.weak (count_degree R j hw)

end Qatlib.Papers.QAOACSP16.MainResults.Partition
