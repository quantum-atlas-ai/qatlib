/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ShortRoutes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation of two fixed vertices

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Absence of any path of length at most three between two sites.
The trivial path is explicitly excluded. -/
def Far (G : SimpleGraph V) (i j : V) :=
  i ≠ j ∧ ¬ G.Adj i j ∧ (¬ ∃ u, G.Adj i u ∧ G.Adj u j) ∧ (¬ ∃ u v, route G i u v j)

omit [Fintype V] [DecidableEq V] in
/-- Three raw steps would contradict separation, even if an edge were
traversed twice. -/
theorem Far.three {G : SimpleGraph V} {i j : V} (h : Far G i j)
    (u v : V) (hu : G.Adj i u) (hv : G.Adj u v) (hj : G.Adj v j) : False := by
  have hi : i ≠ v := fun he => h.2.1 (he.symm ▸ hj)
  have hk : u ≠ j := fun he => h.2.1 (he ▸ hu)
  exact h.2.2.2 ⟨u,v,hu,hv,hj,hi,hk⟩

omit [Fintype V] [DecidableEq V] in
/-- Separation is symmetric. -/
theorem Far.symm {G : SimpleGraph V} {i j : V} (h : Far G i j) : Far G j i := by
  refine ⟨h.1.symm,fun he => h.2.1 he.symm,?_,?_⟩
  · rintro ⟨u,hu,hv⟩
    exact h.2.2.1 ⟨u,hv.symm,hu.symm⟩
  rintro ⟨u,v,hu,hv,hj,_⟩
  exact h.three v u hj.symm hv.symm hu.symm

/-- Probability of a two-step connection. -/
theorem two_chance (p : unitInterval) {i j : V} (h : i ≠ j) :
    chance p {G : SimpleGraph V | ∃ u, G.Adj i u ∧ G.Adj u j} ≤
      (Fintype.card V:ℝ)*(p:ℝ)^2 := by
  let F := fun u : V => {G : SimpleGraph V | G.Adj i u ∧ G.Adj u j}
  have he : {G : SimpleGraph V | ∃ u, G.Adj i u ∧ G.Adj u j} =
      ⋃ u ∈ Finset.univ, F u := by ext G; simp [F]
  rw [he]
  simpa only [Finset.card_univ] using
    chance_union p Finset.univ F (fun _ _ => two_edges p h)

/-- A union bound for separation of a predetermined pair. -/
theorem not_far (p : unitInterval) {i j : V} (h : i ≠ j) :
    chance p {G : SimpleGraph V | ¬ Far G i j} ≤
      (p:ℝ) + (Fintype.card V:ℝ)*(p:ℝ)^2 + (Fintype.card V:ℝ)^2*(p:ℝ)^3 := by
  let E := {G : SimpleGraph V | G.Adj i j}
  let P := {G : SimpleGraph V | ∃ u, G.Adj i u ∧ G.Adj u j}
  let Q := {G : SimpleGraph V | ∃ u v, route G i u v j}
  have he : {G : SimpleGraph V | ¬ Far G i j} ⊆ (E ∪ P) ∪ Q := by
    intro G hG
    by_contra ht
    exact hG ⟨h,fun hu => ht (.inl (.inl hu)),fun hu => ht (.inl (.inr hu)),
      fun hu => ht (.inr hu)⟩
  refine (measureReal_mono (μ := binomialRandom V p) he).trans
    ((measureReal_union_le (E ∪ P) Q).trans (add_le_add ?_ (route_chance p i j)))
  exact (measureReal_union_le E P).trans (add_le_add (one_edge p i j) (two_chance p h))

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
