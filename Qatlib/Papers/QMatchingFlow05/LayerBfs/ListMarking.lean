/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.GraphConnect.AccessClock.ListOracle

/-!
# List-oracle access in layered breadth-first search

In [AmbainisSpalek2006], Sections 2–3, an adjacency list has a known length in each row
and may contain holes. Layer search queries the row at the front of the queue for
neighbors whose layer is still unassigned. The search for a fixed row uses only its
declared ports. This module gives the coherent marking operation and the final
candidate lookup that precedes the classical layer update.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GraphConnect.AccessClock

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

/-- The list model of Section 2 records a row length bounded by the vertex count, and
each port is either a vertex or a hole. -/
structure ListGraph (n : ℕ) where
  /-- The declared length of each vertex's row. -/
  width : Fin n → ℕ
  /-- The source permits at most as many ports as vertices. -/
  width_le : ∀ u, width u ≤ n
  /-- The entries on the legal ports, with absent values for holes. -/
  entry : (u : Fin n) → Fin (width u) → Option (Fin n)

variable {n : ℕ}

/-- The oracle has the full row address. When the port register is sized for the current
row, positions past another row's declared length have the public hole code. -/
def encodedLayerList (L : ListGraph n) (ports : ℕ) (u : Fin n) (i : Fin ports) :
    Fin (n + 1) :=
  if h : i.val < L.width u then encodeNeighbor (L.entry u ⟨i.val, h⟩) else 0

/-- On the current row, every port of its declared width represents a source entry. -/
@[simp] theorem encoded_layer_list_active (L : ListGraph n) (u : Fin n)
    (i : Fin (L.width u)) :
    encodedLayerList L (L.width u) u i = encodeNeighbor (L.entry u i) := by
  simp [encodedLayerList, i.isLt]

/-- Each legal port has the same source entry when written in an address of width
equal to the vertex count. -/
theorem encoded_layer_list_full_port (L : ListGraph n) (u : Fin n) (i : Fin (L.width u)) :
    encodedLayerList L n u (i.castLE (L.width_le u)) = encodedLayerList L (L.width u) u i := by
  simp [encodedLayerList, i.isLt]

/-- A port is a BFS candidate exactly when its entry is a vertex with no assigned layer. -/
def layerCandidate (L : ListGraph n) (layers : Fin n → Option ℕ)
    (u : Fin n) (i : Fin (L.width u)) : Bool :=
  match L.entry u i with
  | none => false
  | some v => (layers v).isNone

/-- The known comparator accepts true neighboring vertices with no assigned layer. -/
def layerLabel (layers : Fin n → Option ℕ) (ports : ℕ) : Fin ports → Fin (n + 1) → Bool :=
  acceptNeighbor fun _ v => (layers v).isNone

/-- No adjacency-list hole is marked for insertion in the breadth-first queue. -/
theorem layer_candidate_hole (L : ListGraph n) (layers : Fin n → Option ℕ)
    (u : Fin n) (i : Fin (L.width u)) (hi : L.entry u i = none) :
    layerCandidate L layers u i = false := by
  simp [layerCandidate, hi]

/-- The oracle comparator gives exactly the BFS predicate, including the hole case. -/
theorem encoded_layer_list_marks (L : ListGraph n) (layers : Fin n → Option ℕ)
    (u : Fin n) :
    (fun i => layerLabel layers (L.width u) i (encodedLayerList L (L.width u) u i)) =
      layerCandidate L layers u := by
  funext i
  rw [encoded_layer_list_active]
  cases h : L.entry u i <;> simp [layerCandidate, layerLabel, h]

/-- With one global address format, the same list word acts on arbitrary states.
The additional slots past this row's declared length are unmarked. -/
theorem layer_full_list_marks (L : ListGraph n) (layers : Fin n → Option ℕ)
    (u : Fin n) (ψ : QState (Fin n × Bool)) :
    let word := listMarkWord (R := Fin n) (layerLabel layers n)
    QueryCount word = 2 ∧
      Run (listOracle (encodedLayerList L n)) word (listRowState u ψ) =
        listRowState u (ApplyGate (BitOracleOn fun i =>
          if h : i.val < L.width u then layerCandidate L layers u ⟨i.val, h⟩ else false) ψ) := by
  refine ⟨(list_mark_word_resources (R := Fin n) (layerLabel layers n)).1, ?_⟩
  rw [list_mark_word_run]
  apply congrArg (fun f : Fin n → Bool => listRowState u (ApplyGate (BitOracleOn f) ψ))
  funext i
  by_cases hi : i.val < L.width u
  · cases h : L.entry u ⟨i.val, hi⟩ <;>
      simp [encodedLayerList, layerLabel, layerCandidate, hi, h]
  · simp [encodedLayerList, layerLabel, hi, acceptNeighbor, decodeNeighbor]

/-- At a fixed queue front and layer array, replacing Boolean queries by actual list
lookups preserves the search and pays twice the Boolean query count. -/
theorem layer_list_search_simulates (L : ListGraph n) (layers : Fin n → Option ℕ)
    (u : Fin n) (c : Circuit (Fin (L.width u) × Bool)) (ψ : QState (Fin (L.width u) × Bool)) :
    let word := listSearchWord (R := Fin n) (layerLabel layers (L.width u)) c
    QueryCount word = 2 * QueryCount c ∧
      Run (listOracle (encodedLayerList L (L.width u))) word (listRowState u ψ) =
        listRowState u (Run (BitOracleOn (layerCandidate L layers u)) c ψ) := by
  simpa only [encoded_layer_list_marks] using
    list_search_word_simulates (encodedLayerList L (L.width u)) (layerLabel layers (L.width u))
      u c ψ

/-- A measured port can be checked before insertion. Two queries suffice, and a hole
or an already layered vertex leaves the initially false flag false. -/
theorem layer_list_verifies (L : ListGraph n) (layers : Fin n → Option ℕ)
    (u : Fin n) (i : Fin (L.width u)) :
    let word := listMarkWord (R := Fin n) (layerLabel layers (L.width u))
    QueryCount word = 2 ∧
      Run (listOracle (encodedLayerList L (L.width u))) word
          (listRowState u (Ket (i, false))) =
        listRowState u (Ket (i, layerCandidate L layers u i)) := by
  refine ⟨(list_mark_word_resources (R := Fin n) (layerLabel layers (L.width u))).1, ?_⟩
  rw [list_mark_word_verify]
  exact congrArg (fun f : Fin (L.width u) → Bool => listRowState u (Ket (i, f i)))
    (encoded_layer_list_marks L layers u)

/-- With the current row fixed, measuring a reported entry gives the BFS neighbor to
insert, or none if the entry is a hole. The readout pays a single query on a report. -/
theorem layer_list_output_law (L : ListGraph n) (u : Fin n)
    (search : PMF (Option (Fin (L.width u)) × ℕ)) :
    (listOutputLaw (encodedLayerList L (L.width u)) u search).map
        (fun out => (out.1.bind decodeNeighbor, out.2)) =
      search.map (fun out => (out.1.bind (L.entry u),
        2 * out.2 + if out.1.isSome then 1 else 0)) := by
  rw [list_output_law_eq, PMF.map_comp]
  congr 1
  funext out
  rcases out with ⟨candidate, cost⟩
  cases candidate <;> simp

/-- Assign the next layer and append a successfully reported neighbor to the queue. -/
def appendLayerNeighbor (layers : Fin n → Option ℕ) (queue : List (Fin n)) (depth : ℕ) :
    Option (Fin n) → (Fin n → Option ℕ) × List (Fin n)
  | none => (layers, queue)
  | some v => (Function.update layers v (some (depth + 1)), queue ++ [v])

/-- If the verified search returned port `i` at logical cost `q`, the actual
readout inserts its unassigned vertex and pays exactly `2 * q + 1` list queries. -/
theorem layer_list_append_verified (L : ListGraph n) (layers : Fin n → Option ℕ)
    (queue : List (Fin n)) (depth : ℕ) (u : Fin n) (i : Fin (L.width u)) (q : ℕ)
    (hmark : layerCandidate L layers u i = true) :
    ∃ v, L.entry u i = some v ∧ layers v = none ∧
      ((listOutputLaw (encodedLayerList L (L.width u)) u (PMF.pure (some i, q))).map
        (fun out => (appendLayerNeighbor layers queue depth (out.1.bind decodeNeighbor), out.2))) =
      PMF.pure ((Function.update layers v (some (depth + 1)), queue ++ [v]), 2 * q + 1) := by
  cases hi : L.entry u i with
  | none => simp [layerCandidate, hi] at hmark
  | some v =>
    refine ⟨v, rfl, ?_, ?_⟩
    · simpa [layerCandidate, hi] using hmark
    · simp [list_output_law_eq, PMF.pure_map, hi, appendLayerNeighbor]

end Qatlib.Papers.QMatchingFlow05.LayerBfs
