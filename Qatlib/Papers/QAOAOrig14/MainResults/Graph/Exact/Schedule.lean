/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Full
public import Qatlib.Papers.QAOAOrig14.MainResults.Program

@[expose] public section

/-!
# Feeding the exact angle codes to the actual gate sequence
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization Schedule
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {p D : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] (hd : ∀ i, G.degree i ≤ D+1)
  [Fintype (Kind (2 * widthSum D p))]

/-- In the exact native-rotation model, applying the emitted controls
to the counted gate schedule produces the maximal measured mean.
The number of physical gates and slots is separate from the cost
of the classical arithmetic. -/
theorem scheduled_optimum {x : Coord p → ℝ} (hx : Reads (graphAnswer hd p) x) :
    let C := instanceOf G
    let a := decode x
    let L := C.program p a.1 a.2
    let W := word L
    a ∈ box p ∧
    Runs 2 L (circuit p a.1 a.2 C.cost) (G.edgeFinset.card * p + p)
      (p * (G.edgeFinset.card + Fintype.card V)) ∧
    IsUnitaryCircuit W ∧ QueryCount W = 0 ∧
    (∑ z, ‖Run 1 W (plus V) z‖^2 * cut G.edgeFinset z) = maximum C p := by
  let C := instanceOf G
  let a := decode x
  have h := graph_exact hd hx
  have hw := C.program_runs (k := 2) (width G) a.1 a.2
  have ho := C.program_output a.1 a.2
  refine ⟨h.2.1,?_,ho.1,ho.2.1,?_⟩
  · simpa only [C,a,Fintype.card_coe,show max (1:ℕ) 2 = 2 by decide] using hw
  have hc : C.cost = cut G.edgeFinset := instance_cost G
  refine Eq.trans ?_ h.2.2
  unfold Clauses.mean
  exact Finset.sum_congr rfl fun z _ =>
    congrArg₂ (· * ·) (ho.2.2.2 z) (congrFun hc.symm z)

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
