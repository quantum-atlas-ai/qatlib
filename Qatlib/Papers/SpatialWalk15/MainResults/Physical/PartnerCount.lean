/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower counting bound for admissible cut switches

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}


/-- Each forbidden first or second endpoint eliminates at most k²
choices of the remote internal edge. -/
theorem excluded (hg : UniformDegree G k) (S : Finset V) (u v : V) :
    (arrows G Sᶜ Sᶜ).card ≤ (partners G S u v).card + 2*k^2 := by
  let X := arrows G (G.neighborFinset u) Finset.univ
  let Y := arrows G Finset.univ (G.neighborFinset v)
  have h₁ : (arrows G Sᶜ Sᶜ) ⊆ partners G S u v ∪ (X ∪ Y) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,he⟩ := mem_arrows.mp h
    by_cases hu : G.Adj u x
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_arrows.mpr ⟨by rwa [mem_neighborFinset],Finset.mem_univ _,he⟩))
    by_cases hv : G.Adj v y
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (mem_arrows.mpr ⟨Finset.mem_univ _,by rwa [mem_neighborFinset],he⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hu,hv⟩)
  have hd := (uniform_iff _ _).mp hg
  have h₂ : X.card = k*k := by
    unfold X
    rw [outgoing hg,card_neighborFinset_eq_degree,hd u]
  have h₃ : Y.card = k*k := by
    unfold Y
    rw [flip,outgoing hg,card_neighborFinset_eq_degree,hd v]
  have ht := (Finset.card_le_card h₁).trans (Finset.card_union_le _ _)
  have hu := Finset.card_union_le X Y
  rw [sq]
  omega

/-- Pair of oriented edges. -/
abbrev EdgePair (V : Type) := Σ _ : V × V, V × V

/-- All switches with the first edge in S. -/
def moves (G : SimpleGraph V) (S : Finset V) : Finset (EdgePair V) :=
  (arrows G S S).sigma (fun p => partners G S p.1 p.2)

/-- Two disjoint directed edges give an allowed record exactly under
the local pair conditions. -/
theorem mem_moves : (⟨(u,v),(x,y)⟩ : EdgePair V) ∈ moves G S ↔ Pair G S u v x y := by
  rw [moves,Finset.mem_sigma]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.left,h.right⟩⟩

/-- A deterministic lower bound at each sampled graph, in natural
numbers so it remains valid when the second factor is truncated. -/
theorem moves_count (hg : UniformDegree G k) (hj : cut G S = j) :
    (S.card*k-j)*((Fintype.card V-S.card)*k-j-2*k^2) ≤ (moves G S).card := by
  have h₁ := split hg S
  have h₂ := split hg Sᶜ
  rw [cut_compl,Finset.card_compl,hj] at h₂
  rw [hj] at h₁
  have ht (p : V × V) (_ : p ∈ arrows G S S) :
      (Fintype.card V-S.card)*k-j-2*k^2 ≤ (partners G S p.1 p.2).card := by
    have he := excluded hg S p.1 p.2
    omega
  rw [moves,Finset.card_sigma]
  have he := Finset.sum_le_sum ht
  rw [Finset.sum_const,smul_eq_mul,show (arrows G S S).card = S.card*k-j by omega] at he
  exact he

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
