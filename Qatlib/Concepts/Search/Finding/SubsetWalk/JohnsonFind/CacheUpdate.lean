/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.SubsetWalk.JohnsonFind.UniformSubsets
public import Qatlib.Concepts.Search.Walks.WalkSearch.CountedWalk.DataAugmentedSzegedy

@[expose] public section

/-!
# Reversible subset data

A query returns a finite bit string. There is one cache slot per ground-set label and blank
slots outside the subset. This dense representation concerns query cost only. A query XORs
one value into its addressed slot. On a genuine Johnson edge the old and new caches differ
by just the two addressed XOR operations, one to erase the departing entry and one to load
the arriving entry. The operation acts coherently on all superpositions of edge labels.
-/

namespace Qatlib.Concepts.SubsetWalk.JohnsonFind

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.CountedWalk

/-- The actual Johnson edges, with both endpoints retained as a reversible update label. -/
abbrev Edge (n r : ℕ) := {e : Vertex n r × Vertex n r // johnsonAdj e.1 e.2}

/-- A single address query in a bit-string value oracle XORs just that slot. -/
def slotQuery {n b : ℕ} (x : Fin n → Fin b → Bool) (a : Fin n)
    (w : Fin (n * b) → Bool) : Fin (n * b) → Bool :=
  fun j => w j ^^ (if (finProdFinEquiv.symm j).1 = a then
    x a (finProdFinEquiv.symm j).2 else false)

/-- The same query undoes its change on every cache register, including dirty ones. -/
theorem slot_query_involutive {n b : ℕ} (x : Fin n → Fin b → Bool) (a : Fin n) :
    Function.Involutive (slotQuery x a) := by
  intro w
  funext j
  simp [slotQuery]

/-- The two directed set differences of an edge determine the two queried addresses. -/
theorem edge_addresses {n r : ℕ} (e : Edge n r) :
    ∃ a b, e.1.1.1 \ e.1.2.1 = {a} ∧ e.1.2.1 \ e.1.1.1 = {b} := by
  exact Finset.card_eq_one.mp e.2 |>.elim fun a ha =>
    Finset.card_eq_one.mp (johnsonAdj_symm e.2) |>.elim fun b hb => ⟨a, b, ha, hb⟩

/-- The cache bits in the packed query register, including blank slots. -/
def packedCache {n b : ℕ} (x : Fin n → Fin b → Bool) (s : Finset (Fin n)) :
    Fin (n * b) → Bool :=
  fun j => if (finProdFinEquiv.symm j).1 ∈ s then
    x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 else false

/-- Coherently load the cache into a blank register beside the uniform subset state. -/
noncomputable def uniformCached {n r b : ℕ} (x : Fin n → Fin b → Bool) :
    QState (Vertex n r × (Fin (n * b) → Bool)) :=
  dataTagEmbed (n * b) (fun v => packedCache x v.1) (uniformState n r)

/-- Attaching the actual oracle values preserves the marked subset probability. -/
theorem uniform_cached_marked_mass {n r b : ℕ} (hr : r ≤ n) (x : Fin n → Fin b → Bool)
    (S : Finset (Vertex n r)) :
    MeasureProb (uniformCached x) (dataTagMarked (n * b) S) =
      (S.card : ℝ) / (n.choose r : ℝ) := by
  rw [uniformCached, dataTagMeasure, uniform_marked_mass hr]

/-- Inserting an uncached address performs one slot query on the packed cache. -/
theorem slot_query_insert {n b : ℕ} (x : Fin n → Fin b → Bool)
    (s : Finset (Fin n)) (a : Fin n) (ha : a ∉ s) :
    slotQuery x a (packedCache x s) = packedCache x (insert a s) := by
  funext j
  by_cases hj : j.divNat = a
  · simp [slotQuery, packedCache, hj, ha]
  · simp [slotQuery, packedCache, hj]

/-- A word of coherent slot queries, with the first address acting last. -/
def querySlots {n b : ℕ} (x : Fin n → Fin b → Bool)
    (addresses : List (Fin n)) (w : Fin (n * b) → Bool) : Fin (n * b) → Bool :=
  addresses.foldr (slotQuery x) w

/-- Loading all listed subset addresses prepares exactly the packed cache from blank,
and the word has one query per member. -/
theorem setup_query_word {n r b : ℕ} (x : Fin n → Fin b → Bool) (v : Vertex n r) :
    querySlots x v.1.toList (fun _ => false) = packedCache x v.1 ∧
      v.1.toList.length = r := by
  refine ⟨?_, by simp [v.2]⟩
  suffices h : ∀ l : List (Fin n), l.Nodup →
      querySlots x l (fun _ => false) = packedCache x l.toFinset by
    simpa using h v.1.toList (Finset.nodup_toList _)
  intro l
  induction l with
  | nil =>
    intro _
    funext j
    simp [querySlots, packedCache]
  | cons a l ih =>
    intro h
    have hn := List.nodup_cons.mp h
    change slotQuery x a (querySlots x l (fun _ => false)) = _
    rw [ih hn.2, slot_query_insert x _ a (by simpa using hn.1), List.toFinset_cons]

/-- An edge's two queries erase the departing label and load the arriving label.
Reversing the two queries recovers the original cache. -/
theorem update_query_word {n r b : ℕ} (x : Fin n → Fin b → Bool) (e : Edge n r)
    {a c : Fin n} (ha : e.1.1.1 \ e.1.2.1 = {a}) (hc : e.1.2.1 \ e.1.1.1 = {c}) :
    querySlots x [c, a] (packedCache x e.1.1.1) = packedCache x e.1.2.1 ∧
    querySlots x [a, c] (packedCache x e.1.2.1) = packedCache x e.1.1.1 := by
  have ham := Finset.mem_sdiff.mp (show a ∈ e.1.1.1 \ e.1.2.1 by simp [ha])
  have hcm := Finset.mem_sdiff.mp (show c ∈ e.1.2.1 \ e.1.1.1 by simp [hc])
  let s := e.1.1.1 ∩ e.1.2.1
  have hs : insert a s = e.1.1.1 := by
    ext i
    simp only [Finset.mem_insert, s, Finset.mem_inter]
    constructor
    · rintro (rfl | ⟨hi, _⟩)
      · exact ham.1
      · exact hi
    · intro hi
      by_cases hj : i ∈ e.1.2.1
      · exact Or.inr ⟨hi, hj⟩
      · exact Or.inl (by simpa [ha] using Finset.mem_sdiff.mpr ⟨hi, hj⟩)
  have ht : insert c s = e.1.2.1 := by
    ext i
    simp only [Finset.mem_insert, s, Finset.mem_inter]
    constructor
    · rintro (rfl | ⟨_, hi⟩)
      · exact hcm.1
      · exact hi
    · intro hi
      by_cases hj : i ∈ e.1.1.1
      · exact Or.inr ⟨hj, hi⟩
      · exact Or.inl (by simpa [hc] using Finset.mem_sdiff.mpr ⟨hi, hj⟩)
  have h₁ := slot_query_insert x s a (by simp [s, ham.2])
  have h₂ := slot_query_insert x s c (by simp [s, hcm.2])
  rw [hs] at h₁
  rw [ht] at h₂
  simp only [querySlots, List.foldr_cons, List.foldr_nil]
  rw [← h₁, ← h₂, slot_query_involutive x a _, slot_query_involutive x c _]
  exact ⟨rfl, rfl⟩

/-- A controlled slot query leaves the coherent address label unchanged. -/
noncomputable def controlledSlotGate {I : Type} [DecidableEq I] {n b : ℕ}
    (x : Fin n → Fin b → Bool) (a : I → Fin n) :
    Matrix (I × (Fin (n * b) → Bool)) (I × (Fin (n * b) → Bool)) ℂ :=
  dataTagGate (n * b) fun i j => if (finProdFinEquiv.symm j).1 = a i then
    x (a i) (finProdFinEquiv.symm j).2 else false

/-- Multiplexing a slot query over the labels remains a single reversible unitary. -/
theorem controlled_slot_gate_unitary {I : Type} [Fintype I] [DecidableEq I] {n b : ℕ}
    (x : Fin n → Fin b → Bool) (a : I → Fin n) :
    controlledSlotGate x a ∈ Matrix.unitaryGroup (I × (Fin (n * b) → Bool)) ℂ :=
  dataTagGate_unitary _ _

/-- A controlled query applies the selected slot operation on each basis label. -/
theorem controlled_slot_gate_ket {I : Type} [Fintype I] [DecidableEq I] {n b : ℕ}
    (x : Fin n → Fin b → Bool) (a : I → Fin n) (i : I) (w : Fin (n * b) → Bool) :
    ApplyGate (controlledSlotGate x a) (Ket (i, w)) = Ket (i, slotQuery x (a i) w) := by
  change ApplyGate (permMatrix _) (Ket _) = _
  let d : I → Fin (n * b) → Bool := fun i j => if (finProdFinEquiv.symm j).1 = a i then
    x (a i) (finProdFinEquiv.symm j).2 else false
  change ApplyGate (permMatrix (dataTagUpdate _ d)) (Ket _) = Ket (dataTagUpdate _ d (i, w))
  exact applyGate_permMatrix_ket (dataTagUpdate_involutive _ d) _

/-- The coherent composition of multiplexed queries in a fixed address schedule. -/
noncomputable def coherentSlotWord {I : Type} [Fintype I] [DecidableEq I] {n b : ℕ}
    (x : Fin n → Fin b → Bool) (addresses : List (I → Fin n)) :
    Matrix (I × (Fin (n * b) → Bool)) (I × (Fin (n * b) → Bool)) ℂ :=
  addresses.foldr (fun a M => controlledSlotGate x a * M) 1

/-- A coherent query word executes the address list selected by each surviving label. -/
theorem coherent_slot_word_ket {I : Type} [Fintype I] [DecidableEq I] {n b : ℕ}
    (x : Fin n → Fin b → Bool) (addresses : List (I → Fin n))
    (i : I) (w : Fin (n * b) → Bool) :
    ApplyGate (coherentSlotWord x addresses) (Ket (i, w)) =
      Ket (i, querySlots x (addresses.map fun a => a i) w) := by
  induction addresses with
  | nil => simp [coherentSlotWord, querySlots, ApplyGate]
  | cons a rest ih =>
    change ApplyGate (controlledSlotGate x a * coherentSlotWord x rest) (Ket (i, w)) = _
    rw [applyGate_mul, ih, controlled_slot_gate_ket]
    rfl

/-- Fixed-size subsets admit one multiplexed address query per member. This
coherent schedule maps every blank basis register to precisely its subset cache. -/
theorem coherent_setup_queries {n r b : ℕ} (x : Fin n → Fin b → Bool) :
    ∃ addresses : List (Vertex n r → Fin n), addresses.length = r ∧
      ∀ v : Vertex n r, ApplyGate (coherentSlotWord x addresses) (Ket (v, fun _ => false)) =
        Ket (v, packedCache x v.1) := by
  classical
  let a (i : Fin r) (v : Vertex n r) : Fin n :=
    v.1.toList[i.val]'(by simp [v.2])
  refine ⟨List.ofFn a, List.length_ofFn, fun v => ?_⟩
  rw [coherent_slot_word_ket]
  have hlist : ((List.ofFn a).map fun f => f v) = v.1.toList := by
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp [v.2]
    · intro i hi hj
      simp [a]
  rw [hlist, (setup_query_word x v).1]

/-- Two multiplexed queries transform coherent old-cache basis states into new-cache states.
Both address selectors depend only on the edge label. -/
theorem coherent_edge_update {n r b : ℕ} (x : Fin n → Fin b → Bool)
    (depart arrive : Edge n r → Fin n)
    (hd : ∀ e, e.1.1.1 \ e.1.2.1 = {depart e})
    (ha : ∀ e, e.1.2.1 \ e.1.1.1 = {arrive e}) (e : Edge n r) :
    ApplyGate (controlledSlotGate x arrive)
      (ApplyGate (controlledSlotGate x depart) (Ket (e, packedCache x e.1.1.1))) =
        Ket (e, packedCache x e.1.2.1) ∧
    ApplyGate (controlledSlotGate x depart)
      (ApplyGate (controlledSlotGate x arrive) (Ket (e, packedCache x e.1.2.1))) =
        Ket (e, packedCache x e.1.1.1) := by
  obtain ⟨h₁, h₂⟩ := update_query_word x e (hd e) (ha e)
  simp only [controlled_slot_gate_ket]
  exact ⟨congrArg (fun w => Ket (e, w)) h₁, congrArg (fun w => Ket (e, w)) h₂⟩

end Qatlib.Concepts.SubsetWalk.JohnsonFind
