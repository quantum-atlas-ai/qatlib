/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.UniformDraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directed edge counts for cuts in a regular graph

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


/-- Directed edges from S to T. -/
def arrows (G : SimpleGraph V) (S T : Finset V) :=
  (S ×ˢ T).filter (fun p => G.Adj p.1 p.2)

/-- Number of crossing edges, counted from the S endpoint. -/
def cut (G : SimpleGraph V) (S : Finset V) := (arrows G S Sᶜ).card

omit [Fintype V] [DecidableEq V] in
/-- Membership of an ordered pair in the directed edge set. -/
theorem mem_arrows : (u,v) ∈ arrows G S T ↔ u ∈ S ∧ v ∈ T ∧ G.Adj u v := by
  simp [arrows,and_assoc]

omit [Fintype V] [DecidableEq V] in
/-- The reverse directed edges give the same count. -/
theorem flip (G : SimpleGraph V) (S T : Finset V) :
    (arrows G S T).card = (arrows G T S).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · rintro ⟨u,v⟩ hv
    obtain ⟨hu,hv,he⟩ := mem_arrows.mp hv
    exact mem_arrows.mpr ⟨hv,hu,he.symm⟩
  · intro x _ y _ he
    exact Prod.swap_injective he
  rintro ⟨u,v⟩ hv
  obtain ⟨hu,hv,he⟩ := mem_arrows.mp hv
  exact ⟨(v,u),mem_arrows.mpr ⟨hv,hu,he.symm⟩,rfl⟩

omit [DecidableEq V] in
/-- Fubini identity for an unrestricted second endpoint. -/
theorem sum_arrows {M : Type*} [AddCommMonoid M] (G : SimpleGraph V)
    (S : Finset V) (f : V → V → M) :
    ∑ p ∈ arrows G S Finset.univ, f p.1 p.2 = ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, f i j := by
  rw [arrows,Finset.sum_filter,Finset.sum_product]
  simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]

omit [DecidableEq V] in
/-- All oriented edges leaving S count once toward its degree sum. -/
theorem outgoing (hg : UniformDegree G k) (S : Finset V) :
    (arrows G S Finset.univ).card = S.card*k := by
  have hd (i : V) : G.degree i = k := (uniform_iff G k).mp hg i
  have he := sum_arrows G S (fun _ _ => (1:ℕ))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one,card_neighborFinset_eq_degree,
    hd] using he

/-- Partition the oriented edges according to the second endpoint. -/
theorem split (hg : UniformDegree G k) (S : Finset V) :
    (arrows G S S).card + cut G S = S.card*k := by
  have he : arrows G S S ∪ arrows G S Sᶜ = arrows G S Finset.univ := by
    ext ⟨u,v⟩
    by_cases h : v ∈ S <;> simp [mem_arrows,h]
  have hd : Disjoint (arrows G S S) (arrows G S Sᶜ) := by
    rw [Finset.disjoint_left]
    rintro ⟨u,v⟩ hv hu
    exact Finset.mem_compl.mp (mem_arrows.mp hu).2.1 (mem_arrows.mp hv).2.1
  rw [cut,← Finset.card_union_of_disjoint hd,he,outgoing hg]

/-- The complement has the same cut. -/
theorem cut_compl (G : SimpleGraph V) (S : Finset V) : cut G Sᶜ = cut G S := by
  rw [cut,compl_compl,flip,cut]

/-- Each vertex of S can have at most |S|−1 internal neighbors.
The cruder bound by |S| suffices for cuts of size one or two. -/
theorem tiny (hg : UniformDegree G k) (hk : 3 ≤ k) (hs : 0 < S.card)
    (hl : S.card ≤ 2) : 0 < cut G S := by
  have hu : (arrows G S S).card ≤ S.card*S.card := by
    rw [arrows,← Finset.card_product]
    exact Finset.card_filter_le _ _
  have ht := Nat.mul_lt_mul_of_pos_left (show S.card < k by omega) hs
  have hf := split hg S
  omega

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
