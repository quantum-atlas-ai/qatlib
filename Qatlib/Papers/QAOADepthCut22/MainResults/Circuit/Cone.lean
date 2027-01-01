/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Layer

@[expose] public section

/-!
# The exact Heisenberg cone of an edge measurement

At each step backwards the mixer contributes gates at the current
sites and the cost contributes all incident edges. The clipped
circuit has the same Heisenberg readout as the original, without
requiring high girth or a product input. The same statement holds
if we always use the largest retained edge set at every layer.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
open SimpleGraph

variable {p k D : ℕ} {E : Finset (Sym2 V)}

variable {G : SimpleGraph V} [G.LocallyFinite]

omit [Fintype V] in
theorem treeEdges_step (p : ℕ) (h : G.Adj u v) :
    treeEdges G p u v ⊆ treeEdges G (p+1) u v := by
  intro e
  cases p with
  | zero =>
    simp only [treeEdges,downward,Finset.union_empty,Finset.mem_insert,
      Finset.notMem_empty,or_false]
    exact Or.inl
  | succ k =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨a,hx⟩ := (treeEdges_iff h).mp he
      have inc := sitesAt_mono (u := u) (v := v) (G := G) (Nat.le_succ k)
      exact (treeEdges_iff h).mpr ⟨a,hx.imp (inc _) (inc _)⟩

/-- The cone at arbitrary depth, in ket order. The first cost layer
uses the largest neighbourhood. -/
def cone (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (D : ℕ) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (V → Bool) (V → Bool) ℂ
  | 0, _, _ => 1
  | k+1, β, γ => cone G u v D k (fun r => β r.succ) (fun r => γ r.succ) *
      localStep G u v k D (β 0) (γ 0)

/-- Support at radius `p` of the clipped Heisenberg operator. -/
theorem cone_support (D : ℕ) (β γ : Fin p → ℝ) (h : ActsOn (sitesAt G 0 u v) A) :
    ActsOn (sitesAt G p u v) (pull (cone G u v D p β γ) A) := by
  induction p with
  | zero => simpa [pull,cone] using! h
  | succ k ih =>
    rw [cone,pull_mul]
    exact localStep_support _ _ _ (ih _ _)

/-- Any intermediate subgraph containing the entire edge cone
gives exactly the same operator. -/
theorem pull_cone (D : ℕ) (β γ : Fin p → ℝ) (a : G.Adj u v)
    (h : ActsOn (sitesAt G 0 u v) A) (he : ∀ e ∈ E, e ∈ G.edgeSet)
    (hs : treeEdges G p u v ⊆ E) :
    pull (circuit p β γ (scaledCost D E)) A = pull (cone G u v D p β γ) A := by
  induction p with
  | zero => rfl
  | succ k ih =>
    rw [circuit,cone,pull_mul,pull_mul,ih _ _ ((treeEdges_step k a).trans hs)]
    exact step_trim _ _ _ (cone_support D _ _ h) he hs

/-- The two-spin observable is supported on the two endpoints. -/
theorem readout_support (G : SimpleGraph V) [G.LocallyFinite] (u v : V) :
    ActsOn (sitesAt G 0 u v) (bitZ u * bitZ v) :=
  (ActsOn.on_z (Finset.mem_union_left _ (root_mem G 0 v u))).mul
    (ActsOn.on_z (Finset.mem_union_right _ (root_mem G 0 u v)))

variable [Fintype G.edgeSet]

/-- Equation (4.1) before contraction with the input state. This
also bounds the operator support, even if the graph has short cycles. -/
theorem edge_cone (D : ℕ) (β γ : Fin p → ℝ) (a : G.Adj u v) :
    let K := pull (circuit p β γ (scaledCost D G.edgeFinset)) (bitZ u * bitZ v)
    K = pull (cone G u v D p β γ) (bitZ u * bitZ v) ∧ ActsOn (sitesAt G p u v) K := by
  intro K
  have h : K = pull (cone G u v D p β γ) (bitZ u * bitZ v) :=
    pull_cone D β γ a (readout_support _ _ _) (fun _ he => mem_edgeFinset.mp he)
      (fun _ he => mem_edgeFinset.mpr (tree_edge a he))
  exact ⟨h, h.symm ▸ cone_support D β γ (readout_support G u v)⟩

/-- The edge expectation in the full system is the one obtained by
using only the selected edges. Boundary-to-boundary edges are absent. -/
theorem restrict_edge (D : ℕ) (β γ : Fin p → ℝ) (a : G.Adj u v) :
    expectation β γ (scaledCost D G.edgeFinset) (fun x => (parity x s(u,v) : ℂ)) =
      expectation β γ (scaledCost D (treeEdges G p u v)) (fun x => (parity x s(u,v) : ℂ)) := by
  rw [heisenberg,heisenberg]
  change star (plus V) ⬝ᵥ pull (circuit p β γ (scaledCost D G.edgeFinset))
    (driver (fun x => parity x s(u,v))) *ᵥ plus V =
    star (plus V) ⬝ᵥ pull (circuit p β γ (scaledCost D (treeEdges G p u v)))
    (driver (fun x => parity x s(u,v))) *ᵥ plus V
  rw [parity_driver,(edge_cone D β γ a).1,
    pull_cone D β γ a (readout_support _ _ _) (fun _ he => tree_edge a he) (Finset.Subset.refl _)]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
