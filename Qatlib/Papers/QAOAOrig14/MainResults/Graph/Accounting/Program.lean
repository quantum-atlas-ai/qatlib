/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Refinement

@[expose] public section

/-!
# The finite graph preprocessor with an accuracy guarantee

The program takes one marked type per edge, as in Equation (25).
Charge one update per classified edge, followed by the step count
for table evaluation and comparison. This arithmetic model excludes
classification, bit complexity, state preparation and measurement.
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ i, G.degree i ≤ D+1)

/-- Fixed-precision preprocessing returns angles, their predicted mean and
the total number of charged steps. -/
def program (p k : ℕ) : Angles p × ℝ × ℕ :=
  let N := resolution G.edgeFinset.card (Fintype.card V) p k
  let w := count hd p
  let r := search w.1.1 w.1.2 p N
  (angles r.1,r.2.1,w.2+r.2.2)

/-- Explicit preprocessing bound, polynomial in m, n and k at fixed p and D. -/
def budget (m n D p k : ℕ) :=
  let r := (resolution m n p k + 1) ^ (2*p)
  m + ((r+1)*tableCost (2 * widthSum D p) p + r)

/-- The same run attains the claimed precision in physical expectation
and respects the preprocessing bound, including the weight updates. -/
theorem program_output (p k : ℕ) :
    let y := program hd p k
    y.1 ∈ box p ∧
    y.2.1 = (instanceOf G).mean y.1.1 y.1.2 ∧
    |y.2.1 - maximum (instanceOf G) p| ≤ 1/((k:ℝ)+1) ∧
    y.2.2 ≤ budget G.edgeFinset.card (Fintype.card V) D p k := by
  let N := resolution G.edgeFinset.card (Fintype.card V) p k
  let r := search (occurring hd p) (occurrences hd p) p N
  have he : r.2.1 = objective (instanceOf G) (angles r.1) := by
    have hv : r.2.1 = (row (occurring hd p) (occurrences hd p) r.1).1 :=
      select_value _ _ _
    exact hv.trans (evaluate _ _ hd).1
  obtain ⟨h₁,h₂⟩ := refined_spec hd p k
  rw [program,count_spec]
  refine ⟨h₁,he,?_,Nat.add_le_add_left (search_cost _ _ p N) _⟩
  change |r.2.1 - _| ≤ _
  rw [he]
  exact h₂

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
