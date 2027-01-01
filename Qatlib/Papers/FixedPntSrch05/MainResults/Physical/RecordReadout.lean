/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CoherentLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resolving each stopping amplitude before terminal measurement

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

variable [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

/-- Conditional slice of the final coherent state, with its original norm. -/
def branch (R : Record q C) (M : I → Bool) (ψ : QState I) (c : C) : QState I :=
  fun i => (circuit R M ψ q *ᵥ pack R.start ψ) (c,i)

/-- The empty history has exactly the measured live vector. -/
theorem remaining (R : Record q C) (M : I → Bool) (ψ : QState I) :
    branch R M ψ R.start = live M ψ q := by
  funext i
  have hn : ∀ k, R.start ≠ R.hit k := fun k => (R.separate k).symm
  simp [branch,history,Finset.sum_apply,pack,hn]

/-- The unique nonzero bit reads out the measured halt vector at that step. -/
theorem recorded (R : Record q C) (M : I → Bool) (ψ : QState I) (k : Fin q) :
    branch R M ψ (R.hit k) = halt M ψ k.val := by
  funext i
  simp [branch,history,Finset.sum_apply,pack,R.distinct.eq_iff,R.separate]

/-- No unassigned record value has amplitude. -/
theorem unused (R : Record q C) (M : I → Bool) (ψ : QState I) (c : C)
    (hc : c ∉ Set.range (label R)) : branch R M ψ c = 0 := by
  have hn : c ≠ R.start := fun h => hc ⟨none,h.symm⟩
  have hh : ∀ k, c ≠ R.hit k := fun k h => hc ⟨some k,h.symm⟩
  funext i
  simp [branch,history,Finset.sum_apply,pack,hn,hh]

/-- Eliminating the unused labels yields exactly the measured distribution
for every data event, without conditioning on a nonempty target. -/
theorem discard (R : Record q C) (M P : I → Bool) (ψ : QState I) (b : Bool) :
    (∑ c : C, mass P b (branch R M ψ c)) = output M P b ψ q := by
  let g (c : C) := mass P b (branch R M ψ c)
  have hz (c : C) (hc : c ∉ Set.range (label R)) : g c = 0 := by
    simp [g,unused R M ψ c hc,mass_sum,BornProb]
  rw [← Fintype.sum_of_injective (label R) (injective R)
    (fun o => g (label R o)) g hz (fun _ => rfl),Fintype.sum_option]
  simp only [g,label,recorded,remaining,output]
  rw [Fin.sum_univ_eq_sum_range (fun j => mass P b (halt M ψ j))]
  exact add_comm _ _

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
