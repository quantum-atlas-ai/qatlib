/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.Primitives.TriangleContracts
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

@[expose] public section

/-!
# Edge-constrained triangle-search guarantees

`lemma1_answer` collects the guarantees supplied by an `EdgeTriSearch`: sound output, rejection
when no suitable triangle exists, a finite-seed failure bound, and a query-cost bound. The
underlying search perspective is described in [Grover1996].

## Main statements

* `lemma1_answer`: correctness, failure-count, and cost guarantees conditional on an
  `EdgeTriSearch`.

## References

* [Grover, 1996][Grover1996]
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Concepts.WalkSearch.Primitives

open Qatlib.Concepts.WalkSearch.Primitives

/-- Collects soundness, rejection, the inverse-power failure-count bound, and the stated
logarithmic square-root cost bound of an `EdgeTriSearch`. -/
theorem lemma1_answer (ets : EdgeTriSearch) {n : ℕ} (G : UGraph n)
    (E : Finset (Fin n × Fin n)) (floor : ℕ) :
    (∀ (ρ : ets.seed) {a b c : Fin n}, ets.run G E floor ρ = some (a, b, c) →
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a, b) ∈ E ∧ (a, b) ∈ G.edges ∧
        (a, c) ∈ G.edges ∧ (b, c) ∈ G.edges) ∧
    (∀ (ρ : ets.seed),
      (∀ a b c : Fin n, ¬(a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a, b) ∈ E ∧
        (a, b) ∈ G.edges ∧ (a, c) ∈ G.edges ∧ (b, c) ∈ G.edges)) →
      ets.run G E floor ρ = none) ∧
    ((∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a, b) ∈ E ∧
        (a, b) ∈ G.edges ∧ (a, c) ∈ G.edges ∧ (b, c) ∈ G.edges) →
      ((@Finset.univ ets.seed ets.seedFin).filter
          (fun ρ : ets.seed => ets.run G E floor ρ = none)).card *
        (floor + 1) ^ ets.cExp ≤ @Fintype.card ets.seed ets.seedFin) ∧
    (∀ (ρ : ets.seed), ets.cost G E floor ρ ≤
      ets.κ * (Nat.log 2 (E.card + n * (E ∩ G.edges).card + 1) + 2) *
        (Nat.sqrt E.card + Nat.sqrt (n * (E ∩ G.edges).card) + 1)) :=
  by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ a b c h
    exact ets.sound G E floor ρ h
  · intro ρ h
    exact ets.reject G E floor ρ h
  · intro h
    exact ets.finds G E floor h
  · intro ρ
    exact ets.charges G E floor ρ

end Qatlib.Concepts.WalkSearch.Primitives
