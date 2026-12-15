/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.Preentangled.PreentangledGraphConsumers

@[expose] public section

/-!
# Resource ledger for the preentangled cluster program

This ledger follows the same observed leaves as the resource-first J/CZ compiler in
`Qatlib.Concepts.ClusterPatterns.Preentangled.graphProgram`. It charges one message bit
for each recorded binary outcome under a policy that sends that outcome once. The
adaptive phase and basis-change gates are charged at their measurement step, and the
terminal physical Pauli gates are charged separately. A prefix ends at a logical
slot boundary before terminal correction. Communication latency, classical computation,
and finite-gate synthesis are outside this accounting model.
-/

open Qatlib
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.ClusterPatterns.PauliNetwork
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.MbqcFlow.PreEntanglement

/-- Resources charged after initialization, at a slot boundary before terminal correction. -/
structure HistoryLedger where
  preparations : ℕ
  entanglers : ℕ
  measurements : ℕ
  basisGates : ℕ
  sentBits : ℕ
  deriving DecidableEq

/-- The initial preparation and edge lists are charged in full at every slot boundary.
Only measurements within the selected prefix contribute to the remaining counts. -/
noncomputable def historyLedger {n L : ℕ} (gs : GraphWord n L) (k : ℕ) : HistoryLedger :=
  let w := graphSlotCount gs ((List.ofFn (fun t : Fin L => t)).take k)
  ⟨(graphFreshGates n L).length, (graphEdgeGates gs).length, w, 2*w, w⟩

/-- The bounded ordinal of the depth-first observed leaf selected by a history. -/
def networkLeafIndex {n L : ℕ} (gs : GraphWord n L) (h : GraphHistory gs) :
    Fin (2 ^ graphWireCount gs) :=
  ⟨graphHistoryIndex gs h, graphHistoryIndex_lt gs h⟩

/-- Every depth-first leaf ordinal occurs for exactly one canonical history.
The number of observed leaves in the resource-first program is the same cardinal. -/
theorem network_leaf_index_bijective {n L : ℕ} (gs : GraphWord n L) :
    Function.Bijective (networkLeafIndex gs) ∧
      (observedKrausLeaves 1 (graphProgram true gs)).length = 2 ^ graphWireCount gs := by
  classical
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro h h' he
    exact graphHistoryIndex_injective gs (congrArg Fin.val he)
  · rw [graphHistory_card, Fintype.card_fin]
  · rw [observedKrausLeaves_length, graphProgram_leafCount]

/-- Encode one broadcast bit in the observed leaf's binary outcome format. -/
def binaryOutcome (b : Bool) : ℕ × ℕ := (2, (boolEquivFin2 b).val)

/-- Prepending the deterministic preparation or correction gates leaves the observed
outcome record unchanged. -/
private theorem prepend_outcomes {D : ℕ} (Us : List (Operator D)) (leaf : ObservedKrausLeaf D) :
    (graphPrependLeaf Us leaf).outcomes = leaf.outcomes := by
  induction Us with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The observed tail records exactly the bits of its causal measurement message, in order. -/
private theorem tail_outcomes {n L : ℕ} (gs : GraphWord n L) (h : GraphHistory gs)
    (ts : List (Fin L)) (F : PauliFrame n) :
    (graphTailLeaf true gs h ts F).outcomes = (graphTailMessage gs h ts).map binaryOutcome := by
  induction ts generalizing F with
  | nil => simp [graphTailLeaf, prepend_outcomes, graphTailMessage]
  | cons t ts ih =>
    cases hg : gs t with
    | inl p =>
      obtain ⟨i, ζ⟩ := p
      have hm : graphTailMessage gs h (t :: ts) = h.1 t :: graphTailMessage gs h ts := by
        simp [graphTailMessage, graphWireAt, hg]
      rw [hm]
      simp [graphTailLeaf, hg, ObservedKrausLeaf.prepend, graphFrameAdvance, binaryOutcome, ih]
    | inr p =>
      obtain ⟨i, j⟩ := p
      have hm : graphTailMessage gs h (t :: ts) = graphTailMessage gs h ts := by
        simp [graphTailMessage, graphWireAt, hg]
      rw [hm]
      simp [graphTailLeaf, hg, graphFrameAdvance, ih]

/-- The actual resource-first leaf's outcome list is the binary encoding of its entire
measurement message. Each item corresponds to one transmitted bit under the stated policy. -/
theorem network_leaf_outcomes {n L : ℕ} (gs : GraphWord n L) (h : GraphHistory gs) :
    (graphProgramLeaf true gs h).outcomes = (graphMessage gs h).map binaryOutcome := by
  simp only [graphProgramLeaf_eq, ite_true, prepend_outcomes, tail_outcomes, graphMessage,
    graphTailMessage]

/-- The frame needed after a prefix is determined by exactly the outcomes in that prefix's
message. The intervening logical CZ steps update the frame without consuming a bit. -/
theorem frame_eq_of_prefix_message_eq {n L : ℕ} (gs : GraphWord n L)
    {h h' : GraphHistory gs} (ts : List (Fin L)) (F : PauliFrame n)
    (hm : graphTailMessage gs h ts = graphTailMessage gs h' ts) :
    ts.foldl (graphFrameAdvance gs h) F = ts.foldl (graphFrameAdvance gs h') F := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih =>
    cases hg : gs t with
    | inl p =>
      obtain ⟨i, ζ⟩ := p
      have he : h.1 t = h'.1 t ∧ graphTailMessage gs h ts = graphTailMessage gs h' ts := by
        simpa [graphTailMessage, graphWireAt, hg] using hm
      simp only [List.foldl_cons, graphFrameAdvance, hg, he.1]
      exact ih _ he.2
    | inr p =>
      obtain ⟨i, j⟩ := p
      simp only [List.foldl_cons, graphFrameAdvance, hg]
      exact ih _ (by simpa [graphTailMessage, graphWireAt, hg] using hm)

/-- The ledger at any slot boundary splits an actual observed leaf into its spent
preparation, entanglement and measurement costs, the costs of the remaining measurement
steps, and the terminal physical Pauli correction. The prefix message is an initial
segment of the actual leaf record. -/
theorem network_leaf_prefix_ledger {n L : ℕ} (gs : GraphWord n L) (h : GraphHistory gs) (k : ℕ) :
    let ts := List.ofFn (fun t : Fin L => t)
    let spent := historyLedger gs k
    let rest := graphSlotCount gs (ts.drop k)
    let leaf := graphProgramLeaf true gs h
    leaf.gates = spent.preparations + spent.entanglers + spent.basisGates + 2 * rest +
      (graphCorrectionGates gs (graphFinalFrame gs h)).length ∧
    leaf.measurements = spent.measurements + rest ∧
    leaf.outcomes = (graphTailMessage gs h (ts.take k)).map binaryOutcome ++
      (graphTailMessage gs h (ts.drop k)).map binaryOutcome ∧
    (graphTailMessage gs h (ts.take k)).length = spent.sentBits := by
  dsimp only
  set ts := List.ofFn (fun t : Fin L => t)
  have hs : graphSlotCount gs (ts.take k) + graphSlotCount gs (ts.drop k) = graphWireCount gs := by
    calc
      _ = graphSlotCount gs (ts.take k ++ ts.drop k) := by
        simp [graphSlotCount]
      _ = graphWireCount gs := by
        rw [List.take_append_drop, ← graphTailMessage_length gs h]
        exact graphMessage_length gs h
  have ho : graphMessage gs h = graphTailMessage gs h (ts.take k) ++
      graphTailMessage gs h (ts.drop k) := by
    change graphTailMessage gs h ts = _
    calc
      graphTailMessage gs h ts = graphTailMessage gs h (ts.take k ++ ts.drop k) := by
        rw [List.take_append_drop]
      _ = _ := by simp only [graphTailMessage, List.filterMap_append]
  obtain ⟨_, _, _, hg, hm, _, _, hf, he⟩ :=
    preentangled_graph_actual_leaf_and_message_resources n L gs h
  refine ⟨?_, ?_, ?_, graphTailMessage_length gs h _⟩
  · rw [hg, graphCorrectionGates_length]
    change 2 * L + 2 * graphWireCount gs + _ =
      (graphFreshGates n L).length + (graphEdgeGates gs).length +
        2 * graphSlotCount gs (ts.take k) + 2 * graphSlotCount gs (ts.drop k) + _
    rw [hf, he]
    omega
  · exact hm.trans hs.symm
  · rw [network_leaf_outcomes, ho, List.map_append]

/-- The terminal feedback uses at most one X gate and one Z gate per logical wire,
uniformly over the complete measurement history. -/
theorem network_feedback_bound {n L : ℕ} (gs : GraphWord n L) :
    ∀ h : GraphHistory gs, (graphCorrectionGates gs (graphFinalFrame gs h)).length ≤ 2*n := by
  intro h
  rw [graphCorrectionGates_length]
  exact frameCorrectionCost_le _

end Qatlib.Concepts.MbqcFlow.PreEntanglement
