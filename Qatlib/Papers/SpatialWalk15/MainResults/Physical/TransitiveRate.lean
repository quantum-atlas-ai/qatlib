/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularTuning
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Exchangeable
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing one search procedure on vertex-transitive graphs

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
variable {V : Type} [Fintype V] [DecidableEq V] {u v w i j : V} {G : SimpleGraph V}
variable {n k r m : ℕ} {γ t a b c d ε δ η σ : ℝ}
variable {H : Matrix V V ℂ} {ψ x y s : EuclideanSpace ℂ V}


/-- Every pair of vertices is related by a graph-preserving permutation. -/
def SiteSymmetric (G : SimpleGraph V) :=
  ∀ i j, ∃ e : Equiv.Perm V, e i = j ∧ relabel e G = G

omit [Fintype V] [DecidableEq V] in
/-- Check a graph automorphism directly on ordered adjacencies. -/
theorem fixes_graph (e : Equiv.Perm V) (h : ∀ i j, G.Adj (e i) (e j) ↔ G.Adj i j) :
    relabel e G = G := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [relabel_adj,h]

/-- The physical hit curve from a uniform register is the same at all sites. -/
theorem SiteSymmetric.same (h : SiteSymmetric G) (i j : V) (γ t : ℝ) :
    hit G j γ t = hit G i γ t := by
  obtain ⟨e,h₁,h₂⟩ := h i j
  have he := hit_relabel e G i γ t
  rwa [h₁,h₂] at he

/-- Transitivity allows the mark-wise choice for regular graphs with a
one-sided gap to be made once, before learning the marked vertex. -/
theorem symmetric_search (hc : 0 ≤ c) (hl : c < 1) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (k : ℕ),
        SiteSymmetric G → ConnectedBand G k c →
        ∃ γ t : ℝ, 0 < γ ∧ Real.sqrt n ≤ t ∧ t ≤ C*Real.sqrt n ∧ ∀ i, b ≤ hit G i γ t := by
  obtain ⟨b,C,hb,hC,ht⟩ := connected_success hc hl
  refine ⟨b,C,hb,hC,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with n hn hp
  intro G k hg hk
  let i : Fin n := ⟨0,hp⟩
  obtain ⟨γ,t,hγ,hl',hu,hs⟩ := hn G k hk i
  exact ⟨γ,t,hγ,hl',hu,fun j => by rw [hg.same i j]; exact hs⟩

/-- The two-sided norm estimate gives the direct finite bound
with a common γ and t on the original graph. -/
theorem symmetric_gap (h : SiteSymmetric G)
    (hg : Gap (scaledGraph G d) (initial V) c) (hd : 0 < d)
    (hn : 0 < Fintype.card V) (hr : ρ (Fintype.card V) ≤ 1/2) :
    ∃ γ t : ℝ, 0 < γ ∧ Real.pi/2 ≤ ρ (Fintype.card V)*t ∧
      ρ (Fintype.card V)*t ≤ Real.pi/(1-c) ∧
      ∀ i, floorProb c - readCost c*ρ (Fintype.card V) ≤ hit G i γ t := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  have hp := rho_pos hn
  obtain ⟨a,t,ha,_,ht,hu,hv⟩ := hg.search (ket_norm i)
    (by rw [initial_overlap,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]) hp hr
  have hc := hg.bounds.1
  have hu' : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine ⟨a/d,t,by positivity,ht,hu,?_⟩
  intro j
  rw [h.same i j,hit_eq]
  exact hv (-1) (by norm_num)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
