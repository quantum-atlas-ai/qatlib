/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RedirectChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting chord witnesses by injections between finite labelled samples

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}


/-- The sample space of all labelled k-regular graphs. -/
def family (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  Finset.univ.filter (fun G : SimpleGraph V => UniformDegree G k)

/-- Source graph with an additional vertex far from the root. -/
abbrev Source (V : Type) := Σ _ : SimpleGraph V, V

/-- Image data retaining the switched graph and the two new edges. -/
abbrev ImageData (V : Type) := Σ _ : SimpleGraph V, Σ _ : V × V, (V × V)

/-- For each defective ball, the possible remote vertices. -/
def sources (k : ℕ) (i : V) (R : ℕ) : Finset (Source V) :=
  ((family V k).filter fun G => chord G i R).sigma (fun G => (Forest.ball G i (R+2))ᶜ)

/-- Two vertices in the inspected ball, each accompanied by a neighbor. -/
def markers (G : SimpleGraph V) (i : V) (R : ℕ) :
    Finset (Σ _ : V × V, (V × V)) :=
  (Forest.ball G i R ×ˢ Forest.ball G i R).sigma (fun p => G.neighborFinset p.1 ×ˢ G.neighborFinset p.2)

/-- All possible output records. -/
def images (k : ℕ) (i : V) (R : ℕ) : Finset (ImageData V) :=
  (family V k).sigma (fun G => markers G i R)

/-- Membership of a regular graph in the finite sample. -/
theorem in_family : G ∈ family V k ↔ UniformDegree G k := by simp [family]

/-- Switching maps every marked source to at least one record in the
target. The graph order does not change. -/
theorem produces (hk : 0 < k) (p : sources k i R) :
    ∃ b : images k i R, p.val.2 = b.val.2.2.1 ∧
      Valid p.val.1 b.val.2.1.1 b.val.2.1.2 b.val.2.2.1 b.val.2.2.2 ∧
      b.val.1 = swapped p.val.1 b.val.2.1.1 b.val.2.1.2 b.val.2.2.1 b.val.2.2.2 := by
  obtain ⟨⟨G,x⟩,hp⟩ := p
  simp only [sources,Finset.mem_sigma,Finset.mem_filter,in_family,Finset.mem_compl,in_ball] at hp
  obtain ⟨⟨hg,hc⟩,hx⟩ := hp
  obtain ⟨y,hy⟩ := hg.neighbor hk x
  obtain ⟨u,v,h,hu,hv⟩ := redirect hc hx hy
  have he : (⟨swapped G u v x y,⟨(u,v),(x,y)⟩⟩ : ImageData V) ∈ images k i R := by
    simp only [images,markers,Finset.mem_sigma,in_family,Finset.mem_product,in_ball,
      mem_neighborFinset]
    exact ⟨h.regular hg,⟨hu,hv⟩,h.new_edges⟩
  exact ⟨⟨_,he⟩,rfl,h,rfl⟩

/-- Each record determines the original graph and its extra vertex,
proving the required inequality of labelled counts. -/
theorem injection (hk : 0 < k) (i : V) (R : ℕ) :
    (sources k i R).card ≤ (images k i R).card := by
  choose f hf hg hh using (produces (i := i) (R := R) hk)
  refine Finset.card_le_card_of_injective (f := f) ?_
  intro p q he
  obtain ⟨⟨G,x⟩,hp⟩ := p
  obtain ⟨⟨A,y⟩,hq⟩ := q
  have h1 := hf ⟨⟨G,x⟩,hp⟩
  have h2 := hg ⟨⟨G,x⟩,hp⟩
  have h3 := hh ⟨⟨G,x⟩,hp⟩
  rw [he] at h1 h2 h3
  have hx : x = y := h1.trans (hf ⟨⟨A,y⟩,hq⟩).symm
  have ha : G = A := h2.injective (hg ⟨⟨A,y⟩,hq⟩) (h3.symm.trans (hh ⟨⟨A,y⟩,hq⟩))
  subst A
  subst y
  rfl

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
