/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.ChildRegister
public import Qatlib.Papers.BndErrSearch03.MainResults.BoundedSearch

@[expose] public section

/-!
# One coherent level of AND or OR

At an OR node we search for a true child, and at an AND node
we search for a false child. In [HoyerMoscaDeWolf2003, p. 8]
the parent must itself serve as a coherent bounded-error verifier
at the following level. The construction keeps every child record.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L I : Type}

namespace Evaluator

open Finset

variable [Fintype I]

/-- The Boolean connective at the parent, with true selecting an OR
and false selecting an AND. -/
def aggregate (p : Bool) (f : I → (L → Bool) → Bool) (x : L → Bool) : Bool :=
  if count (marks p f x) = 0 then !p else p

/-- Positive polarity is exactly the disjunction of the child values. -/
theorem aggregate_or (f : I → (L → Bool) → Bool) (x : L → Bool) :
    aggregate true f x = true ↔ ∃ i, f i x = true := by
  have h := count_pos (marks true f x)
  simpa [aggregate, Nat.pos_iff_ne_zero, marks] using h

/-- Negative polarity is exactly the conjunction of the child values. -/
theorem aggregate_and (f : I → (L → Bool) → Bool) (x : L → Bool) :
    aggregate false f x = true ↔ ∀ i, f i x = true := by
  have h := not_congr (count_pos (marks false f x))
  simpa [aggregate, Nat.pos_iff_ne_zero, marks] using h

/-- Read an OR or an AND value from a search response. -/
def response (p : Bool) (z : Option I) : Bool := if z.isSome then p else !p

/-- A correct search response always gives the correct parent value. -/
theorem response_correct (p : Bool) (f : I → (L → Bool) → Bool)
    (x : L → Bool) (z : Option I) (hz : correct (marks p f x) z) :
    response p z = aggregate p f x := by
  cases z with
  | none =>
    have hs : count (marks p f x) = 0 := by
      by_contra h
      simp [correct, returned, h] at hz
    simp [response, aggregate, hs]
  | some i =>
    rw [correct_some] at hz
    have hs := (count_pos _).mpr (Exists.intro i hz)
    simp [response, aggregate, hs.ne']

variable [DecidableEq I] (P : I → Evaluator L)

/-- Common padded length of all child circuits. -/
def longest : ℕ := univ.sup fun i => (P i).cost

/-- The common verifier is a family of equal-length routed algorithms. -/
theorem padded (p : Bool) (a : L) (i : I) :
    Routes (longest P) (fun x => (verifier P p).gate x i) :=
  (child_routes P p i).pad a (le_sup (f := fun j => (P j).cost) (mem_univ i))

/-- Flatten the bounded-error search circuit with the child algorithms
substituted for every checker and inverse checker. -/
def parent (p : Bool) (a : L) (i₀ : I) : Evaluator L :=
  let A := search (verifier P p) i₀
  ⟨A.Record, A.seed, A.run, fun r => response p (A.read r),
    A.calls * longest P, A.circuit.routes (padded P p a)⟩

/-- The two-sided error at a parent is no more than one tenth if this
holds individually at each child. -/
theorem parent_computes (p : Bool) (a : L) (i₀ : I)
    (f : I → (L → Bool) → Bool) (h : ∀ i, (P i).computes (f i)) :
    (parent P p a i₀).computes (aggregate p f) := by
  intro x
  let A := search (verifier P p) i₀
  have hc : 9 / 10 ≤ A.prob x (correct (marks p f x)) :=
    (bounded_error_search _ i₀).2 _ _ (reliable P p f h x)
  change A.prob x (fun z => decide (response p z ≠ aggregate p f x)) ≤ 1 / 10
  refine le_trans (A.mono x (g := fun z => !(correct (marks p f x) z)) ?_) ?_
  · intro z hz
    by_cases he : correct (marks p f x) z
    · simp [response_correct p f x z he] at hz
    simp [he]
  rw [Experiment.complement]
  linarith

/-- A common bound on child query counts gives a parent bound with
one additional factor of the search cost at the parent fanout. -/
theorem parent_cost (p : Bool) (a : L) (i₀ : I) {c : ℝ}
    (hc : ∀ i, ((P i).cost : ℝ) ≤ c) :
    ((parent P p a i₀).cost : ℝ) ≤ budget * Real.sqrt (Fintype.card I) * c := by
  have hm : (longest P : ℝ) ≤ c := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (univ : Finset I) ⟨i₀, mem_univ _⟩
      (fun i => (P i).cost)
    rw [longest, hi]
    exact hc i
  change (((search (verifier P p) i₀).calls * longest P : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  exact mul_le_mul (search_calls _ _) hm (Nat.cast_nonneg _)
    (mul_nonneg budget_pos.le (Real.sqrt_nonneg _))

end Evaluator

end Qatlib.Papers.BndErrSearch03.MainResults.Search
