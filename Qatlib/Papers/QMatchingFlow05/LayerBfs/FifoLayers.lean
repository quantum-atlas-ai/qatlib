/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMatchingFlow05.LayerBfs.ListMarking
public import Qatlib.Papers.QMatchingFlow05.LayerBfs.MatrixMarking
public import Mathlib.Data.Finset.Sort

/-!
# FIFO layer discovery and shortest directed paths

[AmbainisSpalek2006], Section 3, pp. 3–4, initializes the queue with the
root and marks each neighbor before appending it. The loop below processes
one layer in queue order and collects newly discovered vertices for the
next layer. Rows are sets of actual neighbors; the set for a list oracle
forgets holes and repeated copies of the same neighbor.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

variable {n : ℕ}

/-- The vertices represented by a possibly padded row, ignoring empty slots. -/
def listNeighbors (L : ListGraph n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ i, L.entry u i = some v

/-- The vertices represented by an adjacency-matrix row. -/
def matrixNeighbors (A : Matrix (Fin n) (Fin n) Bool) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => A u v = true

/-- A physical matrix mark on the current row selects a member of the exact
fresh set inserted by the FIFO sweep. -/
theorem matrix_fresh_iff (A : Matrix (Fin n) (Fin n) Bool) (u v : Fin n)
    (seen : Finset (Fin n)) (layers : Fin n → Option ℕ)
    (hl : ∀ w, layers w = none ↔ w ∉ seen) :
    layerBfsMatrixMark A u layers (u,v) = true ↔ v ∈ matrixNeighbors A u \ seen := by
  rw [layer_bfs_matrix_mark_iff]
  simp [matrixNeighbors,hl]

/-- The image of the marked legal ports is exactly the FIFO's fresh neighbors.
Repeated copies of a vertex in a list produce one queued vertex. -/
theorem list_fresh_iff (L : ListGraph n) (u v : Fin n) (seen : Finset (Fin n))
    (layers : Fin n → Option ℕ) (hl : ∀ w, layers w = none ↔ w ∉ seen) :
    (∃ i, L.entry u i = some v ∧ layerCandidate L layers u i = true) ↔
      v ∈ listNeighbors L u \ seen := by
  simp only [Finset.mem_sdiff,listNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hb⟩
    exact ⟨⟨i,hi⟩,(hl v).mp (by simpa [layerCandidate,hi] using hb)⟩
  · rintro ⟨⟨i,hi⟩,hnew⟩
    exact ⟨i,hi,by simp [layerCandidate,hi,(hl v).mpr hnew]⟩

/-- Process the front rows in FIFO order. Mark their fresh vertices immediately
and append each batch in increasing order within the batch. -/
def drainLayer (N : Fin n → Finset (Fin n)) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n) × List (Fin n)
  | [], seen => (seen, [])
  | u :: us, seen =>
    let next := drainLayer N us (seen ∪ N u)
    (next.1, (N u \ seen).sort ++ next.2)

/-- The drained rows add their union to the visited set; the next queue contains
exactly the added vertices, regardless of overlap among the rows. -/
theorem drain_layer_spec (N : Fin n → Finset (Fin n)) (active : List (Fin n))
    (seen : Finset (Fin n)) (v : Fin n) :
    (v ∈ (drainLayer N active seen).1 ↔ v ∈ seen ∨ ∃ u ∈ active, v ∈ N u) ∧
    (v ∈ (drainLayer N active seen).2 ↔ v ∉ seen ∧ ∃ u ∈ active, v ∈ N u) := by
  induction active generalizing seen with
  | nil => simp [drainLayer]
  | cons u us ih =>
    obtain ⟨hv,hq⟩ := ih (seen ∪ N u)
    simp only [drainLayer, List.mem_append, Finset.mem_sort, Finset.mem_sdiff, hv, hq,
      Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

/-- Every next-layer queue is duplicate-free, including when different processed
vertices or repeated list entries discover the same neighbor. -/
theorem drain_layer_nodup (N : Fin n → Finset (Fin n)) (active : List (Fin n))
    (seen : Finset (Fin n)) : (drainLayer N active seen).2.Nodup := by
  induction active generalizing seen with
  | nil => simp [drainLayer]
  | cons u us ih =>
    apply List.Nodup.append (Finset.sort_nodup _ (· ≤ ·)) (ih (seen ∪ N u))
    intro v hv hw
    have h := (drain_layer_spec N us (seen ∪ N u) v).2.mp hw
    exact h.1 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (by simpa only [Finset.mem_sort] using hv : v ∈ N u \ seen)).1)

/-- The visited set and FIFO queue after a fixed number of whole layers. -/
def layerState (N : Fin n → Finset (Fin n)) (start : Fin n) :
    ℕ → Finset (Fin n) × List (Fin n)
  | 0 => ({start}, [start])
  | d+1 =>
    let st := layerState N start d
    drainLayer N st.2 st.1

/-- A directed walk of the prescribed exact length in the source graph. -/
def lengthWalk (N : Fin n → Finset (Fin n)) (start : Fin n) : ℕ → Fin n → Prop
  | 0, v => v = start
  | d+1, v => ∃ u, lengthWalk N start d u ∧ v ∈ N u

/-- The first discovered layer is the minimum length of a directed walk. -/
def shortestAt (N : Fin n → Finset (Fin n)) (start : Fin n) (d : ℕ) (v : Fin n) : Prop :=
  lengthWalk N start d v ∧ ∀ t < d, ¬lengthWalk N start t v

/-- A successor of a vertex discovered before depth d is already reachable by depth d. -/
private theorem extend_shorter (N : Fin n → Finset (Fin n)) (start : Fin n)
    {v u : Fin n} {t d : ℕ} (ht : t < d) (hu : lengthWalk N start t u) (hv : v ∈ N u) :
    ∃ k ≤ d, lengthWalk N start k v := ⟨t+1,ht, u,hu,hv⟩

/-- The cumulative visited set through depth d consists of vertices reachable
within d arcs. The FIFO queue for depth d consists precisely of vertices at
shortest distance d. -/
theorem layer_state_shortest (N : Fin n → Finset (Fin n)) (start : Fin n) (d : ℕ) :
    ∀ v, (v ∈ (layerState N start d).1 ↔ ∃ t ≤ d, lengthWalk N start t v) ∧
      (v ∈ (layerState N start d).2 ↔ shortestAt N start d v) := by
  induction d with
  | zero => intro v; simp [layerState, shortestAt, lengthWalk]
  | succ d ih =>
    intro v
    let st := layerState N start d
    have hstep := drain_layer_spec N st.2 st.1 v
    have old : v ∈ st.1 ↔ ∃ t ≤ d, lengthWalk N start t v := (ih v).1
    have entry : (∃ u ∈ st.2, v ∈ N u) ↔ ∃ u, shortestAt N start d u ∧ v ∈ N u := by
      simp only [st, (ih _).2]
    have newWalk (hw : lengthWalk N start (d+1) v) (hno : v ∉ st.1) :
        ∃ u ∈ st.2, v ∈ N u := by
      obtain ⟨u,hu,hv⟩ := hw
      refine entry.mpr ⟨u,⟨hu,?_⟩,hv⟩
      intro t ht hp
      exact hno (old.mpr (extend_shorter N start ht hp hv))
    have fromQueue (h : ∃ u ∈ st.2, v ∈ N u) : lengthWalk N start (d+1) v := by
      obtain ⟨u,hu,hv⟩ := entry.mp h
      exact ⟨u,hu.1,hv⟩
    change (_ ∈ (drainLayer N st.2 st.1).1 ↔ _) ∧ (_ ∈ (drainLayer N st.2 st.1).2 ↔ _)
    rw [hstep.1,hstep.2]
    constructor
    · constructor
      · rintro (h | h)
        · obtain ⟨t,ht,hv⟩ := old.mp h
          exact ⟨t,by omega,hv⟩
        · exact ⟨d+1,le_rfl,fromQueue h⟩
      · rintro ⟨t,ht,hv⟩
        by_cases ho : v ∈ st.1
        · exact Or.inl ho
        · have htd : t = d+1 := by
            by_contra h
            exact ho (old.mpr ⟨t,by omega,hv⟩)
          exact Or.inr (newWalk (htd ▸ hv) ho)
    · constructor
      · rintro ⟨hno,hq⟩
        exact ⟨fromQueue hq, fun t ht hw => hno (old.mpr ⟨t,by omega,hw⟩)⟩
      · rintro ⟨hw,hmin⟩
        have hno : v ∉ st.1 := by
          intro h
          obtain ⟨t,ht,hv⟩ := old.mp h
          exact hmin t (by omega) hv
        exact ⟨hno,newWalk hw hno⟩

/-- A minimum walk length to a fixed vertex is unique. -/
private theorem shortest_unique (N : Fin n → Finset (Fin n)) (start v : Fin n)
    {j k : ℕ} (hj : shortestAt N start j v) (hk : shortestAt N start k v) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hk.2 j h hj.1).elim
  · exact h
  · exact (hj.2 k h hk.1).elim

/-- Every smaller depth on a shortest walk occurs as a first discovery of
some vertex. -/
private theorem shortest_prefix (N : Fin n → Finset (Fin n)) (start : Fin n) (d : ℕ)
    {v : Fin n} (hv : shortestAt N start d v) (t : ℕ) (ht : t ≤ d) :
    ∃ u, shortestAt N start t u := by
  induction d generalizing v with
  | zero =>
    have he : t = 0 := by omega
    subst t
    exact ⟨v,hv⟩
  | succ d ih =>
    by_cases he : t=d+1
    · exact he ▸ ⟨v,hv⟩
    · obtain ⟨u,hu,hstep⟩ := hv.1
      refine ih ⟨hu,?_⟩ (by omega)
      intro s hs hw
      exact hv.2 (s+1) (by omega) ⟨u,hw,hstep⟩

/-- In a graph with n vertices there can be no first discovery at depth n or later. -/
theorem shortest_below_card (N : Fin n → Finset (Fin n)) (start v : Fin n) (d : ℕ)
    (hv : shortestAt N start d v) : d < n := by
  classical
  choose f hf using fun t : Fin (d+1) => shortest_prefix N start d hv t.val (by omega)
  have hinj : Function.Injective f := by
    intro a b h
    exact Fin.ext (shortest_unique N start (f b) (h ▸ hf a) (hf b))
  simpa using Fintype.card_le_of_injective f hinj

/-- Read a vertex's recorded layer from the finite sequence of queue frontiers;
absence from all n frontiers is reported as infinity. -/
def reportedLayer (N : Fin n → Finset (Fin n)) (start v : Fin n) : Option ℕ :=
  (List.range n).find? fun d => v ∈ (layerState N start d).2

/-- The finite FIFO output equals d exactly when d is the least directed walk
length to that vertex. -/
theorem reported_layer_eq_some (N : Fin n → Finset (Fin n)) (start v : Fin n) (d : ℕ) :
    reportedLayer N start v = some d ↔ shortestAt N start d v := by
  constructor
  · intro h
    exact (layer_state_shortest N start d v).2.mp (of_decide_eq_true (List.find?_some (p := fun j => decide (v ∈ (layerState N start j).2)) h))
  · intro hd
    cases h : reportedLayer N start v with
    | none =>
      have hm := (List.find?_eq_none.mp h) d (List.mem_range.mpr (shortest_below_card N start v d hd))
      exact (hm (decide_eq_true ((layer_state_shortest N start d v).2.mpr hd))).elim
    | some j =>
      have hj := (layer_state_shortest N start j v).2.mp (of_decide_eq_true (List.find?_some (p := fun j => decide (v ∈ (layerState N start j).2)) h))
      rw [shortest_unique N start v hj hd]

/-- A vertex receives the infinity label precisely if it is unreachable. -/
theorem reported_layer_eq_none (N : Fin n → Finset (Fin n)) (start v : Fin n) :
    reportedLayer N start v = none ↔ ¬∃ t, lengthWalk N start t v := by
  classical
  constructor
  · intro h he
    have hm : shortestAt N start (Nat.find he) v :=
      ⟨Nat.find_spec he, fun t ht hw => (Nat.not_lt_of_ge (Nat.find_min' he hw)) ht⟩
    have := (reported_layer_eq_some N start v _).mpr hm
    simp [h] at this
  · intro he
    cases h : reportedLayer N start v with
    | none => rfl
    | some j => exact (he ⟨j, ((reported_layer_eq_some N start v j).mp h).1⟩).elim

end Qatlib.Papers.QMatchingFlow05.LayerBfs
