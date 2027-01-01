/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Weighted
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Select

@[expose] public section

/-!
# Classical angle search using only the table of marked edge types

At a given resolution evaluate the same finite program at every grid
point. The returned angles are chosen by actual objective comparisons.
No further quantum samples are used in this selection.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

open Optimization
variable {N : ℕ} (S : Finset (Kind q)) (w : Kind q → ℕ)

/-- Table evaluation at the specified grid index. -/
def row (g : Grid p N) :=
  let y := weighted (angles g).1 (angles g).2 S w
  (y.1.re,y.2)

/-- Scan the grid from a feasible seed. -/
def search (p N : ℕ) : Grid p N × ℝ × ℕ :=
  select (row S w) (fun _ => 0,fun _ => 0) Finset.univ.toList

/-- The returned value is maximal among the classical table evaluations. -/
theorem highest (g : Grid p N) :
    (row S w g).1 ≤ (row S w (search S w p N).1).1 := by
  rw [search,← select_value]
  exact select_upper _ _ _ _ (by simp)

/-- The entire cost consists of at most one more table evaluation than
the number of grid points and one comparison per grid point. -/
theorem search_cost (p N : ℕ) :
    (search S w p N).2.2 ≤
      ((N+1)^(2*p)+1)*tableCost q p + (N+1)^(2*p) := by
  have hw (i : Grid p N) : (row S w i).2 ≤ tableCost q p := weighted_bound _ _ _ _
  simpa only [search,Finset.length_toList,Finset.card_univ,grid_count]
    using select_cost (row S w) (fun _ => 0,fun _ => 0) hw Finset.univ.toList

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ i, G.degree i ≤ D+1)

/-- The angles returned from the graph's type weights. -/
def choice (p N : ℕ) : Angles p :=
  angles (search (occurring hd p) (occurrences hd p) p N).1

/-- Every physical grid objective is bounded by the returned objective. -/
theorem dominates (g : Grid p N) :
    objective (instanceOf G) (angles g) ≤ objective (instanceOf G) (choice hd p N) := by
  have he (b : Grid p N) :
      (row (occurring hd p) (occurrences hd p) b).1 =
      objective (instanceOf G) (angles b) := (evaluate _ _ hd).1
  rw [← he,choice,← he]
  exact highest _ _ _

/-- Fixed-precision classical selection followed by a single circuit
with expectation within ε of the continuous maximum. -/
theorem choice_accuracy (p : ℕ) {ε : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hmesh : scale G.edgeFinset.card (Fintype.card V) p / ε ≤ N) :
    choice hd p N ∈ box p ∧
      maximum (instanceOf G) p - ε ≤ objective (instanceOf G) (choice hd p N) := by
  obtain ⟨g,hg⟩ := near_maximum (instanceOf G) p hε hN (by
    rw [Fintype.card_coe]; exact hmesh)
  exact ⟨angles_mem hN _,hg.trans (dominates hd g)⟩

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
