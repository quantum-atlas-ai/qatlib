/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Strike verified solutions from the residual search predicate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


/-- Any statistic of the stored solutions and the elapsed lookup count. -/
abbrev Reward (N : ℕ) := Finset (Fin N) → ℕ → ℝ

/-- At each step, mask out the addresses recorded so far. Four expired
calls stop the search. A hit is verified, inserted into the stored set,
and excluded from every later query. The finite horizon can be set to
N+1 and does not require access to the unknown count. -/
def walk (A : Finset (Fin N)) (B : ℕ) :
    ℕ → Finset (Fin N) → Reward N → ℝ
  | 0, M, F => F M 0
  | k+1, M, F => block (A \ M) B 4 fun
    | none, d => F M d
    | some i, d => walk A B k (insert i M) (fun R m => F R (d+m))

/-- Start with an empty list of verified solutions. -/
def enumerate (A : Finset (Fin N)) (B : ℕ) (F : Reward N) :=
  walk A B (N+1) ∅ F

/-- The algorithm neither creates nor destroys probability mass. -/
theorem normalized (A : Finset (Fin N)) (B k : ℕ) (M : Finset (Fin N)) (c : ℝ) :
    walk A B k M (fun _ _ => c) = c := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih =>
    rw [walk]
    refine Eq.trans (congrArg (block (A \ M) B 4) ?_) (constant _ _ _ c)
    funext o d
    cases o with
    | none => rfl
    | some i => exact ih _

/-- A verified result removes exactly one address, never the same address
twice. -/
theorem fresh {A M : Finset (Fin N)} {i : Fin N} (hi : i ∈ A \ M) :
    i ∉ M ∧ A \ insert i M = (A \ M).erase i ∧
      (A \ insert i M).card + 1 = (A \ M).card := by
  have hs : A \ insert i M = (A \ M).erase i := by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    tauto
  rw [hs]
  exact ⟨(Finset.mem_sdiff.mp hi).2,rfl,Finset.card_erase_add_one hi⟩

/-- Comparison on feasible histories alone is sufficient. In particular,
an unverified address cannot affect any expectation. -/
theorem compare (hN : 0 < N) (A : Finset (Fin N)) (B k : ℕ)
    {M : Finset (Fin N)} (hm : M ⊆ A) {F G : Reward N}
    (h : ∀ R, M ⊆ R → R ⊆ A → ∀ d, F R d ≤ G R d) :
    walk A B k M F ≤ walk A B k M G := by
  induction k generalizing M F G with
  | zero => exact h M (Finset.Subset.refl _) hm _
  | succ k ih =>
    rw [walk,walk]
    refine monotone _ _ _ hN (fun d => h M (Finset.Subset.refl _) hm d) ?_
    intro i hi d
    have hsub := Finset.insert_subset (Finset.mem_sdiff.mp hi).1 hm
    exact ih hsub (fun R hr hs m =>
      h R (Finset.Subset.trans (Finset.subset_insert _ _) hr) hs (d+m))

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
