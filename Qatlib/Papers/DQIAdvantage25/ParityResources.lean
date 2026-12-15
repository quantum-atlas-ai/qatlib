/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.DQIAdvantage25.MainResults.Model.CutGirthModel
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

/-!
# Edge and vertex registers of MaxCut DQI

[DQIAdvantage25], Algorithm 1 and Lemma 1. The parity stage writes the
incidence image of the selected edge string into the vertex register.
A vertexwise Hadamard layer follows the decoder-assisted removal of the
edge register. The work of Dicke-state preparation and decoder synthesis
is outside the register and Hadamard counts.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.DQIAdvantage25.ParityResources

open Qatlib.Papers.DQIAdvantage25.MainResults.Model
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Live wires for the selected-edge string and its vertex-parity image. -/
abbrev DqiWire (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {e : Sym2 V // e ∈ G.edgeFinset} ⊕ V

omit [DecidableEq V] in
/-- The two live registers have m and n wires, respectively. -/
theorem live_wires (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (DqiWire G) = numEdges G + numVerts V := by
  simp only [DqiWire, Fintype.card_sum, Fintype.card_coe, numEdges, numVerts]

/-- An incidence write adds each selected edge's column to the supplied target.
Bit addition is modulo two, so executing the same write twice clears its effect. -/
def writeParity (G : SimpleGraph V) [DecidableRel G.Adj] (β : Finset (Sym2 V))
    (target : V → ZMod 2) : V → ZMod 2 :=
  fun v => target v + ∑ e ∈ G.edgeFinset, G.incMatrix (ZMod 2) v e * edgeVec β e

/-- From a clean target the write yields the actual DQI parity image. -/
theorem write_parity_zero (G : SimpleGraph V) [DecidableRel G.Adj] {β : Finset (Sym2 V)}
    (hβ : β ⊆ G.edgeFinset) : writeParity G β 0 = parityVector G β := by
  funext v
  simp only [writeParity, Pi.zero_apply, zero_add, parityVector, Matrix.mulVec, dotProduct]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have hnot : e ∉ β := fun h => he (hβ h)
  simp [edgeVec, hnot]

/-- For each fixed edge string the parity write is a reversible basis operation. -/
theorem write_parity_involutive (G : SimpleGraph V) [DecidableRel G.Adj] (β : Finset (Sym2 V)) :
    Function.Involutive (writeParity G β) := by
  intro target
  funext v
  simp only [writeParity, add_assoc, ← two_mul]
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [ht, zero_mul, add_zero]

/-- Enumerate the vertex Hadamards after identifying vertex wires with Fin n. -/
def vertexHadamards (n : ℕ) : Circuit (Reg n) :=
  reflectionCompile (List.ofFn (fun v : Fin n => Sum.inl (v, Hadamard)))

omit [DecidableEq V] in
/-- The operation word has exactly one charged Hadamard for every vertex wire. -/
theorem vertex_hadamard_count :
    GateCount (vertexHadamards (numVerts V)) = numVerts V := by
  simp [vertexHadamards, gateCount_reflectionCompile]

end Qatlib.Papers.DQIAdvantage25.ParityResources
