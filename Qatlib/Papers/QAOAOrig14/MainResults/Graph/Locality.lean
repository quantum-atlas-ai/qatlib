/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Support
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Success

@[expose] public section

/-!
# From the whole measured graph to a bounded cone

Equations (13)–(25) of arXiv:1411.4028v1. Any intermediate subgraph
containing the relevant edges acts identically on the readout.
Neither the edge identity nor its support needs large girth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


open Sampling
variable [Fintype V] [Fintype G.edgeSet] (β γ : Fin p → ℝ)

/-- Full Heisenberg observable of an edge. -/
def pulled (E : Finset (Sym2 V)) (e : Sym2 V) :=
  pull (circuit p β γ (cut E)) (driver (score e))

/-- Every subgraph containing the necessary edges gives the same
operator on the ambient Hilbert space. -/
theorem localized (h : G.Adj u v) {E : Finset (Sym2 V)}
    (h₁ : treeEdges G p u v ⊆ E) (h₂ : E ⊆ G.edgeFinset) :
    pulled β γ E s(u,v) =
      pull (cone G u v 1 p β (fun i => γ i/2)) (driver (score s(u,v))) := by
  rw [pulled,rescale_all]
  exact pull_cone _ _ _ h (score_support G u v)
    (fun _ he => SimpleGraph.mem_edgeFinset.mp (h₂ he)) h₁

/-- Equation (13) for a marked edge: its support lies in the radius-p
neighborhood of the endpoints, even if that neighborhood has cycles. -/
theorem local_wires (h : G.Adj u v) :
    ActsOn (sitesAt G p u v) (pulled β γ G.edgeFinset s(u,v)) := by
  rw [localized β γ h (fun _ he => SimpleGraph.mem_edgeFinset.mpr (tree_edge h he))
    (Finset.Subset.refl _)]
  exact cone_support _ _ _ (score_support G u v)

/-- Removing all edges outside the cone leaves the operator unchanged. -/
theorem prune (h : G.Adj u v) :
    pulled β γ G.edgeFinset s(u,v) = pulled β γ (treeEdges G p u v) s(u,v) := by
  have hs : treeEdges G p u v ⊆ G.edgeFinset :=
    fun _ he => SimpleGraph.mem_edgeFinset.mpr (tree_edge h he)
  rw [localized β γ h hs (Finset.Subset.refl _),
    localized β γ h (Finset.Subset.refl _) hs]

/-- The actual distribution of the unscaled MaxCut experiment. -/
def distribution (G : SimpleGraph V) [Fintype G.edgeSet] :=
  law (instanceOf G) β γ

omit [G.LocallyFinite] in
/-- Identity of classical sample expectation and product-state
readout for any real observable. -/
theorem read (f : (V → Bool) → ℝ) :
    ((distribution β γ G).expect f : ℂ) =
      vacuum (pull (circuit p β γ (cut G.edgeFinset)) (driver f)) := by
  unfold distribution law Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
  simp only [instance_cost,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [← expectation_born,heisenberg]
  rfl

/-- An edge mean is computed on the clipped cost with the same angles. -/
theorem local_score (h : G.Adj u v) :
    ((distribution β γ G).expect (score s(u,v)) : ℂ) =
      vacuum (pulled β γ (treeEdges G p u v) s(u,v)) := by
  rw [← prune β γ h]
  exact read β γ _

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
