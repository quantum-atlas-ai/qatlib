/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.Resource.SiteOrder

/-!
# Move a local gate list to the original QITE support

Each instruction acts on one selected physical site or on two
different selected sites. The entire matrix is the identity on the
environment tensored with the local program in register coordinates.
No wire permutation or lookup is charged as a primitive operation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.PhysicalGates

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open LocalSupport

variable {N : ℕ}
open SiteOrder

/-- Rewrite only the wire addresses of a local instruction. -/
def place (S : Finset (Fin N)) : ReflectionGate S.card → ReflectionGate N
  | .inl (i,A) => .inl (site S i,A)
  | .inr (i,j) => .inr (site S i,site S j)

/-- Every gate of a placed circuit stays inside the selected region. -/
theorem place_inside (S : Finset (Fin N)) (g : ReflectionGate S.card) :
    reflectionGateWires (place S g) ⊆ S := by
  rcases g with ⟨i,A⟩ | ⟨i,j⟩
  · simpa only [place,reflectionGateWires,Finset.singleton_subset_iff] using site_mem S i
  · rw [place,reflectionGateWires,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨site_mem S i,site_mem S j⟩

/-- An originally legal gate cannot acquire a wire collision in the placement. -/
theorem place_legal (S : Finset (Fin N)) {g : ReflectionGate S.card}
    (h : reflectionGateLegal g) : reflectionGateLegal (place S g) := by
  rcases g with ⟨i,A⟩ | ⟨i,j⟩
  · exact h
  · exact (site_injective S).ne h

/-- Place an arbitrary single-qubit unitary with the same untouched wires. -/
theorem one_wire (S : Finset (Fin N)) (i : Fin S.card) (A : Matrix Bool Bool ℂ) :
    wireGate N (site S i) A = lift (layout S) (wireGate S.card i A) := by
  ext x y
  rw [wireGate_apply,lift,of_apply,wireGate_apply]
  simp only [untouched_iff S x y i,local_bit]
  by_cases he : (layout S x).1 = (layout S y).1 <;> simp [he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- The original-register CNOT performs the same conditional update
as the compact CNOT and leaves the environment unchanged. -/
theorem two_wires (S : Finset (Fin N)) (i j : Fin S.card) :
    cnotGate N (site S i) (site S j) = lift (layout S) (cnotGate S.card i j) := by
  ext x y
  have hu (b : Bool) : x = Function.update y (site S j) b ↔
      (layout S x).1 = (layout S y).1 ∧
      (layout S x).2 = Function.update (layout S y).2 j b := by
    rw [← (layout S).injective.eq_iff, layout_update, Prod.ext_iff]
  simp only [cnotGate,permMatrix,of_apply,lift,hu,local_bit]
  by_cases he : (layout S x).1 = (layout S y).1 <;> simp [he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- Exact full-register matrix of a placed instruction. -/
theorem gate_matrix (S : Finset (Fin N)) (g : ReflectionGate S.card) :
    reflectionGateMatrix (place S g) = lift (layout S) (reflectionGateMatrix g) := by
  rcases g with ⟨i,A⟩ | ⟨i,j⟩
  · exact one_wire S i A
  · exact two_wires S i j

/-- Tensoring a complete gate list with the idle environment commutes
with sequential composition, in the actual execution order. -/
theorem program_matrix (S : Finset (Fin N)) (gs : List (ReflectionGate S.card)) :
    reflectionProgramMatrix (gs.map (place S)) =
      lift (layout S) (reflectionProgramMatrix gs) := by
  induction gs with
  | nil => exact (lift_one (layout S)).symm
  | cons g gs ih =>
    rw [List.map_cons,reflectionProgramMatrix,ih,gate_matrix,lift_mul,reflectionProgramMatrix]

/-- Physical legality, support, query and gate counts for the same gate list. -/
theorem program_spec (S : Finset (Fin N)) {gs : List (ReflectionGate S.card)}
    (h : reflectionLegal gs) :
    let w := gs.map (place S)
    reflectionLegal w ∧ (∀ g ∈ w, reflectionGateWires g ⊆ S) ∧
    QueryCount (reflectionCompile w) = 0 ∧ GateCount (reflectionCompile w) = gs.length := by
  intro w
  refine ⟨?_,?_,queryCount_reflectionCompile _,(gateCount_reflectionCompile _).trans (List.length_map _)⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact place_legal S (h a ha)
  · intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact place_inside S a

end Qatlib.Papers.QImagTime19.MainResults.Resource.PhysicalGates
