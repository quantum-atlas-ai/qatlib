/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.FixedCenters
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Cut preservation under successive spanning forests

[ApersEtAl22], Theorem 3.5, packs spanning forests of successive edge
remainders. If an omitted edge crosses a shore, each forest must
contain a crossing edge, so the packed and original cut counts agree
after truncation at the number of forests. The exact-count equality
printed in Definition 3.4 fails even for a three-vertex path.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.StarQuotient.Contraction (cutValue NontrivialShore)
open Qatlib.Papers.StarCut22.FixedCenters (IsMinCut)

namespace Qatlib.Papers.StarCut22.MainResults

variable {V E : Type*}

/-- The crossing edges of a shore among a set of indexed edges.
Parallel edges have separate indices. -/
def crossingEdges (source target : E → V) (edges : Finset E) (shore : V → Bool) : Finset E :=
  edges.filter fun e => shore (source e) ≠ shore (target e)

/-- A walk step uses an edge in either orientation. -/
def indexedEdgeStep (source target : E → V) (edges : Finset E) (x y : V) : Prop :=
  ∃ e ∈ edges, (x = source e ∧ y = target e) ∨ (x = target e ∧ y = source e)

/-- A selected edge set spans the current graph when it connects both
ends of each available edge using only selected edges. -/
def SpansIndexedEdges (source target : E → V) (available selected : Finset E) : Prop :=
  selected ⊆ available ∧
    ∀ e ∈ available, Relation.ReflTransGen (indexedEdgeStep source target selected) (source e) (target e)

/-- If the current graph crosses a shore, a spanning edge set also crosses it. -/
theorem spanning_crosses (source target : E → V) (available selected : Finset E)
    (shore : V → Bool) (h : SpansIndexedEdges source target available selected)
    (e : E) (he : e ∈ crossingEdges source target available shore) :
    (crossingEdges source target selected shore).Nonempty := by
  by_contra hnone
  have hsame (i : E) (hi : i ∈ selected) : shore (source i) = shore (target i) := by
    by_contra hne
    exact hnone ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  have hwalk (x y : V)
      (hw : Relation.ReflTransGen (indexedEdgeStep source target selected) x y) :
      shore x = shore y := by
    induction hw with
    | refl => rfl
    | tail _ hs ih =>
      apply ih.trans
      rcases hs with ⟨i, hi, hxy | hxy⟩
      · rw [hxy.1, hxy.2]; exact hsame i hi
      · rw [hxy.1, hxy.2]; exact (hsame i hi).symm
  exact (Finset.mem_filter.mp he).2 (hwalk _ _ (h.2 e (Finset.mem_filter.mp he).1))

variable [DecidableEq E]

/-- The union of the edges returned by all forest queries. -/
def packedEdges : List (Finset E) → Finset E
  | [] => ∅
  | f :: rest => f ∪ packedEdges rest

/-- Each step spans the set of edges that survived the preceding removals. -/
def ForestPacking (source target : E → V) : Finset E → List (Finset E) → Prop
  | _, [] => True
  | available, f :: rest =>
    SpansIndexedEdges source target available f ∧ ForestPacking source target (available \ f) rest

/-- All reported edges are original edges. -/
theorem packed_edges_subset (source target : E → V) (available : Finset E)
    (forests : List (Finset E)) (h : ForestPacking source target available forests) :
    packedEdges forests ⊆ available := by
  induction forests generalizing available with
  | nil => exact Finset.empty_subset _
  | cons f rest ih =>
    exact Finset.union_subset h.1.1 ((ih (available \ f) h.2).trans Finset.sdiff_subset)

omit [DecidableEq E] in
private theorem crossing_mono (source target : E → V) (shore : V → Bool)
    {x y : Finset E} (h : x ⊆ y) :
    crossingEdges source target x shore ⊆ crossingEdges source target y shore :=
  Finset.filter_subset_filter _ h

private theorem crossing_union_card (source target : E → V) (shore : V → Bool)
    (x y : Finset E) (h : Disjoint x y) :
    (crossingEdges source target (x ∪ y) shore).card =
      (crossingEdges source target x shore).card + (crossingEdges source target y shore).card := by
  have hx : crossingEdges source target x shore ⊆ x := Finset.filter_subset _ _
  have hy : crossingEdges source target y shore ⊆ y := Finset.filter_subset _ _
  simpa only [crossingEdges, Finset.filter_union] using Finset.card_union_of_disjoint (h.mono hx hy)

/-- Successive spanning forests preserve all cut counts below the cap and
preserve at least the cap on larger cuts. -/
theorem packed_cut_truncation (source target : E → V) (available : Finset E)
    (shore : V → Bool) (forests : List (Finset E)) (h : ForestPacking source target available forests) :
    min forests.length (crossingEdges source target (packedEdges forests) shore).card =
      min forests.length (crossingEdges source target available shore).card := by
  induction forests generalizing available with
  | nil => simp
  | cons f rest ih =>
    let next := available \ f
    have hu : f ∪ next = available := by
      ext e
      by_cases he : e ∈ f
      · simp [next, he, h.1.1 he]
      · simp [next, he]
    have hremaining := ih next h.2
    have hd := Finset.disjoint_sdiff (s := f) (t := available)
    have hp := packed_edges_subset source target next rest h.2
    have hsum := crossing_union_card source target shore f next hd
    rw [hu] at hsum
    change min (rest.length + 1) (crossingEdges source target (f ∪ packedEdges rest) shore).card = _
    rw [crossing_union_card source target shore f (packedEdges rest) (hd.mono_right hp), hsum]
    change min (rest.length + 1) _ = min (rest.length + 1) _
    by_cases hz : (crossingEdges source target next shore).card = 0
    · have hzero := Finset.card_le_card (crossing_mono source target shore hp)
      omega
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
      have he' := crossing_mono source target shore (Finset.sdiff_subset (s := available) (t := f)) he
      have hpos := Finset.card_pos.mpr (spanning_crosses source target available f shore h.1 e he')
      omega

/-- A concrete spanning tree contradicts the untruncated equality in
Definition 3.4. The middle vertex of a three-vertex path cuts both edges. -/
theorem printed_forest_cut_equality_fails :
    ∃ (source target : Fin 2 → Fin 3) (shore : Fin 3 → Bool),
      ForestPacking source target Finset.univ [Finset.univ] ∧
        (crossingEdges source target (packedEdges [Finset.univ]) shore).card ≠
          min 1 (crossingEdges source target Finset.univ shore).card := by
  let source : Fin 2 → Fin 3 := fun e => if e = 0 then 0 else 1
  let target : Fin 2 → Fin 3 := fun e => if e = 0 then 1 else 2
  let shore : Fin 3 → Bool := fun v => decide (v = 1)
  refine ⟨source, target, shore, ⟨⟨Finset.Subset.rfl, ?_⟩, trivial⟩, ?_⟩
  · intro e he
    exact Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  · decide

variable [Fintype E]

/-- Unweighted capacities encode the set of retained indexed edges. -/
def edgeSetWeight (edges : Finset E) (e : E) : ℕ :=
  if e ∈ edges then 1 else 0

/-- The cut capacity defined for star contraction coincides with the
cardinality of the retained crossing edges. -/
theorem cut_value_edge_set (source target : E → V) (edges : Finset E) (shore : V → Bool) :
    cutValue source target (edgeSetWeight edges) shore = (crossingEdges source target edges shore).card := by
  unfold cutValue
  calc
    _ = ∑ e ∈ edges, if shore (source e) = shore (target e) then 0 else edgeSetWeight edges e := by
      symm
      apply Finset.sum_subset (Finset.subset_univ edges)
      intro e _ he
      simp [edgeSetWeight, he]
    _ = ∑ _e ∈ crossingEdges source target edges shore, (1 : ℕ) := by
      rw [crossingEdges, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : shore (source e) = shore (target e) <;> simp [h, edgeSetWeight, he]
    _ = _ := by simp

/-- If the original minimum lies below the forest cap, the certificate
has the same minimum cut and the same minimum-cut shore. -/
theorem packed_preserves_minimum_below_cap (source target : E → V)
    (available : Finset E) (forests : List (Finset E))
    (h : ForestPacking source target available forests) (shore : V → Bool)
    (hmin : IsMinCut source target (edgeSetWeight available) shore)
    (hsmall : cutValue source target (edgeSetWeight available) shore < forests.length) :
    IsMinCut source target (edgeSetWeight (packedEdges forests)) shore ∧
      cutValue source target (edgeSetWeight (packedEdges forests)) shore =
        cutValue source target (edgeSetWeight available) shore := by
  have cert (q : V → Bool) : min forests.length (cutValue source target (edgeSetWeight (packedEdges forests)) q) =
      min forests.length (cutValue source target (edgeSetWeight available) q) := by
    simp only [cut_value_edge_set]
    exact packed_cut_truncation source target available q forests h
  have hsame : cutValue source target (edgeSetWeight (packedEdges forests)) shore =
      cutValue source target (edgeSetWeight available) shore := by
    have hc := cert shore
    omega
  refine ⟨⟨hmin.1, ?_⟩, hsame⟩
  intro other hother
  have hc := cert other
  have hold := hmin.2 other hother
  omega

/-- A forest query takes the known removed edges and returns a spanning edge
set of the remaining graph, with its query charge. -/
structure ResidualForestQuery (source target : E → V) (edges : Finset E) where
  answer : Finset E → Finset E
  charge : Finset E → ℕ
  spans : ∀ removed, SpansIndexedEdges source target (edges \ removed) (answer removed)

/-- The actual sequence of forest queries and replies, starting with the
known removed set. -/
def forestHistory {source target : E → V} {edges : Finset E}
    (oracle : ResidualForestQuery source target edges) : ℕ → Finset E → List (Finset E)
  | 0, _ => []
  | n + 1, removed =>
    let next := oracle.answer removed
    next :: forestHistory oracle n (removed ∪ next)

/-- Query charge of the same sequence. -/
def forestHistoryCharge {source target : E → V} {edges : Finset E}
    (oracle : ResidualForestQuery source target edges) : ℕ → Finset E → ℕ
  | 0, _ => 0
  | n + 1, removed =>
    oracle.charge removed + forestHistoryCharge oracle n (removed ∪ oracle.answer removed)

omit [Fintype E] in
/-- The query history has the requested length and produces a packing
of spanning edge sets of successive remainders. -/
theorem forest_history_packing {source target : E → V} {edges : Finset E}
    (oracle : ResidualForestQuery source target edges) (n : ℕ) (removed : Finset E) :
    (forestHistory oracle n removed).length = n ∧
      ForestPacking source target (edges \ removed) (forestHistory oracle n removed) := by
  induction n generalizing removed with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih =>
    let next := oracle.answer removed
    have hr : (edges \ removed) \ next = edges \ (removed ∪ next) := by
      ext e
      simp [and_assoc, not_or]
    change (forestHistory oracle n (removed ∪ next)).length + 1 = n + 1 ∧
      (SpansIndexedEdges source target (edges \ removed) next ∧
        ForestPacking source target ((edges \ removed) \ next) (forestHistory oracle n (removed ∪ next)))
    rw [hr]
    exact ⟨congrArg (· + 1) (ih (removed ∪ next)).1,
      oracle.spans removed, (ih (removed ∪ next)).2⟩

omit [Fintype E] in
/-- The construction's total charge is at most the number of forests
times the per-query charge cap. -/
theorem forest_history_charge_le {source target : E → V} {edges : Finset E}
    (oracle : ResidualForestQuery source target edges) (n cap : ℕ) (removed : Finset E)
    (hcap : ∀ banned, oracle.charge banned ≤ cap) :
    forestHistoryCharge oracle n removed ≤ n * cap := by
  induction n generalizing removed with
  | zero => simp [forestHistoryCharge]
  | succ n ih =>
    rw [forestHistoryCharge, Nat.succ_mul, Nat.add_comm (n * cap)]
    exact Nat.add_le_add (hcap _) (ih _)

/-- The low-degree branch can recover the original minimum from its forest
queries whenever a singleton shore has capacity below the chosen cap. -/
theorem low_degree_forest_minimum [DecidableEq V] {source target : E → V} {edges : Finset E}
    (oracle : ResidualForestQuery source target edges) (cap : ℕ)
    (shore : V → Bool) (hmin : IsMinCut source target (edgeSetWeight edges) shore)
    (v : V) (hasOther : ∃ w : V, w ≠ v)
    (hdegree : cutValue source target (edgeSetWeight edges) (fun w => decide (w = v)) < cap) :
    let certificate := packedEdges (forestHistory oracle cap ∅)
    IsMinCut source target (edgeSetWeight certificate) shore ∧
      cutValue source target (edgeSetWeight certificate) shore = cutValue source target (edgeSetWeight edges) shore := by
  obtain ⟨w, hw⟩ := hasOther
  have hshore : NontrivialShore (fun w : V => decide (w = v)) := by
    intro b
    cases b
    · exact ⟨w, by simp [hw]⟩
    · exact ⟨v, by simp⟩
  have hsize := (hmin.2 _ hshore).trans_lt hdegree
  obtain ⟨hlen, hpack⟩ := forest_history_packing oracle cap ∅
  have hlt : cutValue source target (edgeSetWeight edges) shore < (forestHistory oracle cap ∅).length := by
    rw [hlen]
    exact hsize
  exact packed_preserves_minimum_below_cap source target edges (forestHistory oracle cap ∅)
    (by simpa using hpack) shore hmin hlt

omit [Fintype E] in
/-- A union of forests of at most `vertices` edges each has at most
`vertices` times the number of forests many edges. -/
theorem packed_card_le (forests : List (Finset E)) (vertices : ℕ)
    (h : ∀ f ∈ forests, f.card ≤ vertices) :
    (packedEdges forests).card ≤ forests.length * vertices := by
  induction forests with
  | nil => simp [packedEdges]
  | cons f rest ih =>
    calc
      _ ≤ f.card + (packedEdges rest).card := Finset.card_union_le _ _
      _ ≤ vertices + rest.length * vertices :=
        Nat.add_le_add (h f List.mem_cons_self) (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))
      _ = _ := by simp [Nat.succ_mul, Nat.add_comm]

end Qatlib.Papers.StarCut22.MainResults
