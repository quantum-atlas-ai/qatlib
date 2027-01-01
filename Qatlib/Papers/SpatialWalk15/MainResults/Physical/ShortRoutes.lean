/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EdgeEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Short paths between designated sites and triangles at a root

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

/-- A three-step path with no immediate backtracking. The endpoints
may coincide, in which case this is a rooted triangle. -/
def route (G : SimpleGraph V) (i u v j : V) :=
  G.Adj i u ∧ G.Adj u v ∧ G.Adj v j ∧ i ≠ v ∧ u ≠ j

/-- All three unordered edges of a non-backtracking path are distinct. -/
theorem three_edges (p : unitInterval) (i u v j : V) :
    chance p {G : SimpleGraph V | route G i u v j} ≤ (p:ℝ)^3 := by
  by_cases hs : i ≠ u ∧ u ≠ v ∧ v ≠ j ∧ i ≠ v ∧ u ≠ j
  · obtain ⟨hi,hu,hv,h₁,h₂⟩ := hs
    let e : EdgeIndex V := ⟨s(i,u),by simpa using hi⟩
    let f : EdgeIndex V := ⟨s(u,v),by simpa using hu⟩
    let g : EdgeIndex V := ⟨s(v,j),by simpa using hv⟩
    have h₃ : e ≠ f := by
      intro he
      have ht : s(i,u) = s(u,v) := congrArg Subtype.val he
      simp [hi,h₁] at ht
    have h₄ : e ≠ g := by
      intro he
      have ht : s(i,u) = s(v,j) := congrArg Subtype.val he
      exact (Sym2.eq_iff.mp ht).elim (fun h => h₁ h.1) (fun h => hu h.2)
    have h₅ : f ≠ g := by
      intro he
      have ht : s(u,v) = s(v,j) := congrArg Subtype.val he
      simp [hu,h₂] at ht
    have ha := all_bits p ({e,f,g} : Finset (EdgeIndex V))
    have hc : ({e,f,g} : Finset (EdgeIndex V)).card = 3 := by simp [h₃,h₄,h₅]
    rw [hc] at ha
    simpa [route,bits,e,f,g,h₁,h₂] using ha.le
  have he : {G : SimpleGraph V | route G i u v j} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro G ⟨hi,hu,hv,h₁,h₂⟩
    exact hs ⟨hi.ne,hu.ne,hv.ne,h₁,h₂⟩
  rw [he,chance,measureReal_empty]
  exact pow_nonneg p.2.1 _

/-- Sum over the two internal vertices of a three-step route. -/
theorem route_chance (p : unitInterval) (i j : V) :
    chance p {G : SimpleGraph V | ∃ u v, route G i u v j} ≤
      (Fintype.card V:ℝ)^2*(p:ℝ)^3 := by
  let F := fun u v : V => {G : SimpleGraph V | route G i u v j}
  have he : {G : SimpleGraph V | ∃ u v, route G i u v j} =
      ⋃ u ∈ Finset.univ, ⋃ v ∈ Finset.univ, F u v := by ext G; simp [F]
  rw [he]
  have hu := chance_union p Finset.univ (fun u => ⋃ v ∈ Finset.univ, F u v)
    (fun u _ => chance_union p Finset.univ (F u) (fun v _ => three_edges p i u v j))
  rw [Finset.card_univ,← mul_assoc,← sq] at hu
  exact hu

/-- No triangle through the marked vertex. -/
def TriangleFreeAt (G : SimpleGraph V) (i : V) := ¬ ∃ u v, route G i u v i

/-- The probability of a short return through three different edges. -/
theorem triangle_chance (p : unitInterval) (i : V) :
    chance p {G : SimpleGraph V | ¬ TriangleFreeAt G i} ≤
      (Fintype.card V:ℝ)^2*(p:ℝ)^3 := by
  simp only [TriangleFreeAt,not_not]
  exact route_chance p i i

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
