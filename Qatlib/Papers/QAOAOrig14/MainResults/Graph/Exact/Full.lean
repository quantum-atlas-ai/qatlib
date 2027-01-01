/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Algorithm
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Stream

@[expose] public section

/-!
# Exact classical selection and the measured score of the physical circuit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization Accounting
open scoped Classical
variable {m p D : ℕ}
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] (hd : ∀ i, G.degree i ≤ D+1)
variable (e : Fin m ≃ ↥G.edgeFinset) (u v : Fin m → V)
  (he : ∀ i, s(u i,v i) = (e i).val)

variable [Fintype (Kind (2 * widthSum D p))]
include he in
/-- End-to-end work statement from an oriented list of the graph
edges and adjacency lists. The counts include every recursive
visit and every histogram update. The final integer computation
is independent of m in length and has logarithmic bit width. -/
theorem exact_work :
    let P := catalogue p (2 * widthSum D p)
    let a := machine P
    let z := stream hd e u v he p
    let r := produce a z.1.1.2
    let L := m.log2+1
    z.2 ≤ m * (2 * widthSum D p) ∧
    z.1.2 + r.2 = m + instructions a ∧
    (∀ s, 0 < (r.1 s).2 ∧ (r.1 s).2 < 2^(widthFactor a * (L+1)) ∧
      Arithmetic.peak z.1.1.2 (a s).1 < 2^(widthFactor a * (L+1))) ∧
    (∃! x, Reads (interpret (templates P) r.1) x) := by
  have hm : G.edgeFinset.card = m := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm
  refine ⟨stream_visits hd e u v he p,?_⟩
  simp only [stream_data]
  have h := graph_work hd (p := p)
  simp only [hm] at h
  exact h

include he in
/-- Any interpretation of the actual finite output codes recovers
a global optimum in the original mixer and cost angle ranges. The
output phases have algebraic sines and cosines after undoing their
fixed affine normalization. -/
theorem exact_mean :
    let P := catalogue p (2 * widthSum D p)
    let z := stream hd e u v he p
    let r := produce (machine P) z.1.1.2
    let data := interpret (templates P) r.1
    ∀ x, Reads data x → (∀ i, IsAlgebraic ℚ (x i)) ∧
      decode x ∈ box p ∧
      (instanceOf G).mean (decode x).1 (decode x).2 = maximum (instanceOf G) p := by
  simp only [stream_data]
  exact fun _ hx => graph_exact hd hx

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
