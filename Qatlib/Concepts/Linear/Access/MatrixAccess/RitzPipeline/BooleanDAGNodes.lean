/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.MatrixAccess.RitzPipeline.BooleanDAGData

@[expose] public section

/-!
# Reversible implementations of Boolean nodes

`boolean_node_basis` proves that the compiled implementation of a Boolean node XORs its value
into a target wire and preserves every other wire. The source wires precede the target, so each
source is distinct from it.

`boolean_node_resources` proves legality, a bound of fifteen reflection steps, and zero oracle
queries. Conjunction with distinct sources uses the local Toffoli implementation. The circuit
background is described in [BarencoEtAl1995].

## Main statements

* `boolean_node_resources`: legality and gate bounds for one node.
* `boolean_node_basis`: exact action on computational basis states.

## References

* [Barenco et al., 1995][BarencoEtAl1995]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Concepts.MatrixAccess.RitzPipeline
open scoped Classical BigOperators

/-- A source index below `n`, embedded in `Fin L`, is distinct from the target index `n`. -/
private theorem boolean_source_ne_target {n L : ℕ} (h : n < L) (a : Fin n) :
    Fin.castLE h.le a ≠ (⟨n,h⟩ : Fin L) := by
  intro he
  have hv := congrArg Fin.val he
  have ha := a.isLt
  simp only [Fin.val_castLE] at hv
  omega

/-- Embedding two distinct source indices in the larger wire set preserves their distinctness. -/
private theorem boolean_sources_ne {n L : ℕ} (h : n < L) (a b : Fin n)
    (hab : a ≠ b) : Fin.castLE h.le a ≠ Fin.castLE h.le b := by
  intro he
  apply hab
  apply Fin.ext
  simpa only [Fin.val_castLE] using congrArg (fun i : Fin L => i.val) he

/-- A Pauli X gate on wire `t` flips that bit of a computational basis state and preserves every
other bit. -/
private theorem boolean_wire_x_basis {L : ℕ} (t : Fin L) (x : Reg L) :
    ApplyGate (wireGate L t PauliX) (Ket x) =
      Ket (Function.update x t (!(x t))) := by
  rw [applyGate_wireGate_ket]
  cases ht : x t <;> simp [PauliX,permMatrix]

/-- The reflection implementation of a Boolean node is legal, uses at most fifteen steps, and
makes no oracle queries. Its compiled gate count equals its step count. -/
theorem boolean_node_resources {n L : ℕ} (node : BooleanNode n) (h : n < L) :
    reflectionLegal (booleanNodeSteps node h) ∧
    (booleanNodeSteps node h).length ≤ 15 ∧
    QueryCount (reflectionCompile (booleanNodeSteps node h)) = 0 ∧
    GateCount (reflectionCompile (booleanNodeSteps node h)) = (booleanNodeSteps node h).length := by
  have hl : reflectionLegal (booleanNodeSteps node h) ∧
      (booleanNodeSteps node h).length ≤ 15 := by
    cases node with
    | constant b =>
      cases b <;> simp [booleanNodeSteps,reflectionLegal,reflectionGateLegal,pauliX_unitary]
    | neg a =>
      simp [booleanNodeSteps,reflectionLegal,reflectionGateLegal,
        boolean_source_ne_target h a,pauliX_unitary]
    | xor a b =>
      simp [booleanNodeSteps,reflectionLegal,reflectionGateLegal,
        boolean_source_ne_target h a,boolean_source_ne_target h b]
    | conj a b =>
      by_cases hab : a = b
      · subst b
        simp [booleanNodeSteps,reflectionLegal,reflectionGateLegal,
          boolean_source_ne_target h a]
      · have hlegal := toffoliLocalSteps_legal (Fin.castLE h.le a) (Fin.castLE h.le b)
          (⟨n,h⟩ : Fin L) (boolean_sources_ne h a b hab)
          (boolean_source_ne_target h a) (boolean_source_ne_target h b)
        have hlength := toffoliLocalSteps_length (Fin.castLE h.le a) (Fin.castLE h.le b)
          (⟨n,h⟩ : Fin L)
        simp only [booleanNodeSteps,ite_eq_right hab]
        exact ⟨hlegal,by simpa only [hlength] using (le_rfl : (15:ℕ) ≤ 15)⟩
  exact ⟨hl.1,hl.2,queryCount_reflectionCompile _,gateCount_reflectionCompile _⟩

/-- The compiled Boolean-node circuit XORs the node value into target wire `n` on a basis state,
preserving all other wires. -/
theorem boolean_node_basis {n L : ℕ} (node : BooleanNode n) (h : n < L) (x : Reg L) :
    Run (1 : Matrix (Reg L) (Reg L) ℂ) (reflectionCompile (booleanNodeSteps node h)) (Ket x) =
      Ket (Function.update x (⟨n,h⟩ : Fin L)
        (x ⟨n,h⟩ ^^ booleanNodeValue node (fun i => x (Fin.castLE h.le i)))) := by
  cases node with
  | constant b =>
    cases b with
    | false =>
      simp [booleanNodeSteps,booleanNodeValue,reflectionCompile]
    | true =>
      simp only [booleanNodeSteps,booleanNodeValue,reflectionCompile,
        List.map_cons,List.map_nil,run_gate,run_nil,reflectionGateMatrix]
      rw [boolean_wire_x_basis]
      simp
  | neg a =>
    simp only [booleanNodeSteps,booleanNodeValue,reflectionCompile,
      List.map_cons,List.map_nil,run_gate,run_nil,reflectionGateMatrix]
    rw [applyGate_cnotGate_ket L _ _ (boolean_source_ne_target h a),boolean_wire_x_basis]
    simp only [Function.update_self,Function.update_idem]
    congr 2
    cases ht : x (⟨n,h⟩ : Fin L) <;>
      cases ha : x (Fin.castLE h.le a) <;> simp
  | xor a b =>
    simp only [booleanNodeSteps,booleanNodeValue,reflectionCompile,
      List.map_cons,List.map_nil,run_gate,run_nil,reflectionGateMatrix]
    rw [applyGate_cnotGate_ket L _ _ (boolean_source_ne_target h a),
      applyGate_cnotGate_ket L _ _ (boolean_source_ne_target h b)]
    simp [Function.update_of_ne (boolean_source_ne_target h b)]
  | conj a b =>
    by_cases hab : a = b
    · subst b
      simp only [booleanNodeSteps,ite_true,booleanNodeValue,
        reflectionCompile,List.map_cons,List.map_nil,run_gate,run_nil,reflectionGateMatrix]
      rw [applyGate_cnotGate_ket L _ _ (boolean_source_ne_target h a)]
      simp
    · have ht := (local_toffoli_fifteen_exact L (Fin.castLE h.le a) (Fin.castLE h.le b)
        (⟨n,h⟩ : Fin L) (boolean_sources_ne h a b hab)
        (boolean_source_ne_target h a) (boolean_source_ne_target h b)).2.2 x
      simpa only [booleanNodeSteps,ite_eq_right hab,booleanNodeValue] using ht

end Qatlib.Concepts.MatrixAccess.RitzPipeline
