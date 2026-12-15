/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Lattices.FiniteLattice.ShellBounds.LongRangeLatticeShells
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! The explicit coordinate-first route: finish the first coordinate, then
recurse on the remaining coordinates. Every vertex remains an actual grid site. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Qatlib.Concepts.FiniteLattice
open scoped Classical BigOperators

/-- Move along a single finite coordinate from the start toward the endpoint. -/
def coordinateStep {L : ℕ} (a b : Fin L)
    (i : Fin (Nat.dist a.val b.val+1)) : Fin L :=
  if h : a.val ≤ b.val then
    ⟨a.val+i.val, by have hi := i.isLt; have hb := b.isLt; unfold Nat.dist at hi; omega⟩
  else
    ⟨a.val-i.val, by have ha := a.isLt; omega⟩

def coordSegment {L : ℕ} (a b : Fin L) : List (Fin L) :=
  List.ofFn (coordinateStep a b)

private theorem coordinateStep_zero {L : ℕ} (a b : Fin L) :
    coordinateStep a b 0 = a := by
  unfold coordinateStep
  split_ifs <;> apply Fin.ext <;> simp

private theorem coordinateStep_last {L : ℕ} (a b : Fin L) :
    coordinateStep a b (Fin.last (Nat.dist a.val b.val)) = b := by
  apply Fin.ext
  unfold coordinateStep
  split_ifs
  · change a.val+Nat.dist a.val b.val=b.val
    unfold Nat.dist
    omega
  · change a.val-Nat.dist a.val b.val=b.val
    unfold Nat.dist
    omega

/-- The coordinate segment has one vertex for each step plus its starting vertex. -/
theorem coordSegment_length {L : ℕ} (a b : Fin L) :
    (coordSegment a b).length = Nat.dist a.val b.val+1 := by
  exact List.length_ofFn

/-- The first coordinate on the segment is the starting coordinate. -/
theorem coordSegment_head {L : ℕ} (a b : Fin L) :
    (coordSegment a b).head? = some a := by
  simp only [coordSegment,List.ofFn_succ,List.head?_cons,coordinateStep_zero]

/-- The last coordinate on the segment is the destination coordinate. -/
theorem coordSegment_last {L : ℕ} (a b : Fin L) :
    (coordSegment a b).getLast? = some b := by
  rw [coordSegment,List.ofFn_succ_last]
  simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,
    coordinateStep_last]

/-- Strict progress along the coordinate prevents repeated vertices. -/
theorem coordSegment_nodup {L : ℕ} (a b : Fin L) : (coordSegment a b).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  unfold coordinateStep at hv
  split_ifs at hv <;> try dsimp only at hv
  all_goals unfold Nat.dist at hi hj; omega

/-- Consecutive coordinates on the segment differ by one. -/
theorem coordSegment_isChain {L : ℕ} (a b : Fin L) :
    (coordSegment a b).IsChain (fun u v => Nat.dist u.val v.val=1) := by
  apply List.isChain_ofFn.mpr
  intro i hi
  have ha := a.isLt
  have hb := b.isLt
  unfold coordinateStep
  split_ifs <;> try dsimp only
  all_goals unfold Nat.dist at hi ⊢; omega

/-- The segment from a coordinate to itself is its singleton list. -/
theorem coordSegment_self {L : ℕ} (a : Fin L) : coordSegment a a=[a] := by
  obtain ⟨rest,hr⟩ := List.head?_eq_some_iff.mp (coordSegment_head a a)
  have hlen := coordSegment_length a a
  rw [hr] at hlen
  have hz : rest=[] := List.eq_nil_of_length_eq_zero (by simpa using! hlen)
  simpa only [hz] using! hr

def latticeL1Distance {d L : ℕ} (x y : LatticeSite d L) : ℕ :=
  ∑ i, Nat.dist (x i).val (y i).val

def manhattanPath : {d L : ℕ} → LatticeSite d L → LatticeSite d L → List (LatticeSite d L)
  | 0, _, x, _ => [x]
  | _d+1, _L, x, y =>
    (coordSegment (x 0) (y 0)).map (fun a => Fin.cons a (Fin.tail x)) ++
      ((manhattanPath (Fin.tail x) (Fin.tail y)).tail.map (Fin.cons (y 0)))

/-- The lattice L1 distance adds the first-coordinate distance to the tail distance. -/
theorem latticeL1Distance_cons {d L : ℕ} (a b : Fin L) (x y : LatticeSite d L) :
    latticeL1Distance (Fin.cons a x) (Fin.cons b y) =
      Nat.dist a.val b.val+latticeL1Distance x y := by
  simp only [latticeL1Distance,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

/-- The lattice L1 distance from any site to itself is zero. -/
theorem latticeL1Distance_self {d L : ℕ} (x : LatticeSite d L) : latticeL1Distance x x=0 := by
  simp [latticeL1Distance]

/-- The path length in vertices is the L1 distance plus one. -/
theorem manhattanPath_length {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanPath x y).length=latticeL1Distance x y+1 := by
  induction d with
  | zero => simp [manhattanPath,latticeL1Distance]
  | succ d ih =>
    simp only [manhattanPath,List.length_append,List.length_map,List.length_tail,
      coordSegment_length,ih,latticeL1Distance,Fin.sum_univ_succ,Fin.tail]
    omega

/-- The coordinate-first path starts at the given source site. -/
theorem manhattanPath_head {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanPath x y).head?=some x := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [manhattanPath,List.head?_append,List.head?_map,coordSegment_head,
      Option.map_some,Option.some_or,Fin.cons_self_tail]

/-- Every coordinate-first path contains at least its source vertex. -/
theorem manhattanPath_ne_nil {d L : ℕ} (x y : LatticeSite d L) : manhattanPath x y ≠ [] := by
  intro h
  have hh := manhattanPath_head x y
  rw [h] at hh
  cases hh

private theorem getLast_append_tail {α : Type*} (xs ys : List α)
    (he : xs.getLast?=ys.head?) (hy : ys ≠ []) :
    (xs++ys.tail).getLast?=ys.getLast? := by
  cases ys with
  | nil => exact False.elim (hy rfl)
  | cons y ys =>
    cases ys with
    | nil => simpa only [List.tail_cons,List.append_nil,List.head?_cons,List.getLast?_singleton] using! he
    | cons z zs =>
      simp only [List.tail_cons,List.getLast?_append,List.getLast?_cons_cons]
      rw [List.getLast?_eq_some_getLast (by simp),Option.some_or]

/-- The coordinate-first path ends at the given destination site. -/
theorem manhattanPath_last {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanPath x y).getLast?=some y := by
  induction d with
  | zero =>
    have hxy : x=y := by funext i; exact Fin.elim0 i
    simp only [manhattanPath,hxy,List.getLast?_singleton]
  | succ d ih =>
    let xs := (coordSegment (x 0) (y 0)).map (fun a => Fin.cons a (Fin.tail x))
    let ys : List (LatticeSite (d+1) L) :=
      (manhattanPath (Fin.tail x) (Fin.tail y)).map (fun z => Fin.cons (y 0) z)
    have hjoin : xs.getLast?=ys.head? := by
      simp only [xs,ys,List.getLast?_map,List.head?_map,coordSegment_last,
        manhattanPath_head,Option.map_some]
    have hyn : ys ≠ [] := by
      intro hn
      exact manhattanPath_ne_nil (Fin.tail x) (Fin.tail y) (List.eq_nil_of_map_eq_nil hn)
    change (xs++((manhattanPath (Fin.tail x) (Fin.tail y)).tail.map (Fin.cons (y 0)))).getLast?=_
    rw [List.map_tail]
    change (xs++ys.tail).getLast?=_
    rw [getLast_append_tail xs ys hjoin hyn]
    simp only [ys,List.getLast?_map,ih,Option.map_some,Fin.cons_self_tail]

/-- The path from a lattice site to itself is its singleton list. -/
theorem manhattanPath_self {d L : ℕ} (x : LatticeSite d L) : manhattanPath x x=[x] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [manhattanPath,coordSegment_self,ih,List.tail_cons,List.map_nil,
      List.append_nil,List.map_singleton,Fin.cons_self_tail]

private theorem isChain_append_tail {α : Type*} (R : α → α → Prop)
    (xs ys : List α) (hx : xs.IsChain R) (hy : ys.IsChain R)
    (he : xs.getLast?=ys.head?) : (xs++ys.tail).IsChain R := by
  cases ys with
  | nil => simpa using! hx
  | cons y ys =>
    apply hx.append hy.tail
    intro a ha b hb
    rw [he] at ha
    simp only [List.head?_cons,Option.mem_some_iff] at ha
    subst a
    exact hy.rel_head? hb

/-- Each consecutive pair on the path is at L1 distance one. -/
theorem manhattanPath_isChain {d L : ℕ} (x y : LatticeSite d L) :
    (manhattanPath x y).IsChain (fun u v => latticeL1Distance u v=1) := by
  induction d with
  | zero => simp [manhattanPath]
  | succ d ih =>
    let xs := (coordSegment (x 0) (y 0)).map (fun a => Fin.cons a (Fin.tail x))
    let ys : List (LatticeSite (d+1) L) :=
      (manhattanPath (Fin.tail x) (Fin.tail y)).map (fun z => Fin.cons (y 0) z)
    have hx : xs.IsChain (fun u v => latticeL1Distance u v=1) := by
      apply List.isChain_map_of_isChain _ _ (coordSegment_isChain (x 0) (y 0))
      intro a b hab
      simpa only [latticeL1Distance_cons,latticeL1Distance_self,Nat.add_zero] using! hab
    have hy : ys.IsChain (fun u v => latticeL1Distance u v=1) := by
      apply List.isChain_map_of_isChain _ _ (ih (Fin.tail x) (Fin.tail y))
      intro a b hab
      simpa only [latticeL1Distance_cons,Nat.dist_self,Nat.zero_add] using! hab
    have he : xs.getLast?=ys.head? := by
      simp only [xs,ys,List.getLast?_map,List.head?_map,coordSegment_last,
        manhattanPath_head,Option.map_some]
    change (xs++((manhattanPath (Fin.tail x) (Fin.tail y)).tail.map (Fin.cons (y 0)))).IsChain _
    rw [List.map_tail]
    exact isChain_append_tail _ xs ys hx hy he

private theorem head_not_mem_tail {α : Type*} (xs : List α) (x : α)
    (hn : xs.Nodup) (hh : xs.head?=some x) : x ∉ xs.tail := by
  obtain ⟨rest,hr⟩ := List.head?_eq_some_iff.mp hh
  rw [hr,List.tail_cons]
  rw [hr] at hn
  exact (List.nodup_cons.mp hn).1

/-- The coordinate-first path does not revisit a lattice site. -/
theorem manhattanPath_nodup {d L : ℕ} (x y : LatticeSite d L) : (manhattanPath x y).Nodup := by
  induction d with
  | zero => simp [manhattanPath]
  | succ d ih =>
    apply List.Nodup.append
    · apply (coordSegment_nodup (x 0) (y 0)).map
      intro a b hab
      exact congrFun hab 0
    · apply (ih (Fin.tail x) (Fin.tail y)).tail.map
      intro a b hab
      funext i
      exact congrFun hab i.succ
    · intro z hz1 hz2
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hz1
      obtain ⟨u,hu,huEq⟩ := List.mem_map.mp hz2
      have hut : u=Fin.tail x := by
        funext i
        exact (congrFun (ha.trans huEq.symm) i.succ).symm
      rw [hut] at hu
      exact head_not_mem_tail _ _ (ih (Fin.tail x) (Fin.tail y))
        (manhattanPath_head (Fin.tail x) (Fin.tail y)) hu

/-- L1 adjacency means exactly one actual coordinate changes by one. -/
theorem latticeL1Distance_eq_one_steps {d L : ℕ} (x y : LatticeSite d L)
    (h : latticeL1Distance x y=1) :
    ∃ j : Fin d, ((x j).val+1=(y j).val ∨ (y j).val+1=(x j).val) ∧
      ∀ i, i ≠ j → x i=y i := by
  have hex : ∃ j, Nat.dist (x j).val (y j).val ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : latticeL1Distance x y=0 := by simp only [latticeL1Distance,hn,Finset.sum_const_zero]
    omega
  obtain ⟨j,hj⟩ := hex
  have hjle : Nat.dist (x j).val (y j).val ≤ latticeL1Distance x y :=
    Finset.single_le_sum (f := fun i : Fin d => Nat.dist (x i).val (y i).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hjone : Nat.dist (x j).val (y j).val=1 := by omega
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
    (fun i => Nat.dist (x i).val (y i).val) (Finset.mem_univ j)
  change _+Nat.dist (x j).val (y j).val=latticeL1Distance x y at hs
  rw [h,hjone] at hs
  have herase : (∑ i ∈ (Finset.univ : Finset (Fin d)).erase j,
      Nat.dist (x i).val (y i).val)=0 := by omega
  refine ⟨j,?_,?_⟩
  · unfold Nat.dist at hjone
    omega
  · intro i hij
    have hile : Nat.dist (x i).val (y i).val ≤
        ∑ k ∈ (Finset.univ : Finset (Fin d)).erase j, Nat.dist (x k).val (y k).val :=
      Finset.single_le_sum (f := fun k : Fin d => Nat.dist (x k).val (y k).val)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩)
    apply Fin.ext
    exact Nat.eq_of_dist_eq_zero (by omega)

/-- Each successive step changes exactly one coordinate by one. -/
theorem manhattanPath_adjacent_steps {d L : ℕ} (x y : LatticeSite d L)
    (i : ℕ) (hi : i+1 < (manhattanPath x y).length) :
    ∃ j : Fin d,
      ((((manhattanPath x y)[i]'(by omega)) j).val+1=((manhattanPath x y)[i+1] j).val ∨
       ((manhattanPath x y)[i+1] j).val+1=(((manhattanPath x y)[i]'(by omega)) j).val) ∧
      ∀ k, k ≠ j → ((manhattanPath x y)[i]'(by omega)) k=(manhattanPath x y)[i+1] k := by
  exact latticeL1Distance_eq_one_steps _ _
    ((List.isChain_iff_getElem.mp (manhattanPath_isChain x y)) i hi)

/-- No vertex before the last one is the destination. -/
theorem manhattanPath_destination_not_before_last {d L : ℕ} (x y : LatticeSite d L) :
    y ∉ (manhattanPath x y).dropLast := by
  obtain ⟨pre,hp⟩ := List.getLast?_eq_some_iff.mp (manhattanPath_last x y)
  have hn := manhattanPath_nodup x y
  rw [hp] at hn
  have hd := (List.nodup_append.mp hn).2.2
  rw [hp,List.dropLast_append_cons,List.dropLast_singleton,List.append_nil]
  intro hy
  exact hd y hy y (by simp) rfl

#print axioms coordSegment
#print axioms coordSegment_length
#print axioms coordSegment_head
#print axioms coordSegment_last
#print axioms coordSegment_nodup
#print axioms coordSegment_isChain
#print axioms coordSegment_self
#print axioms latticeL1Distance
#print axioms manhattanPath
#print axioms latticeL1Distance_cons
#print axioms latticeL1Distance_self
#print axioms manhattanPath_length
#print axioms manhattanPath_head
#print axioms manhattanPath_ne_nil
#print axioms manhattanPath_last
#print axioms manhattanPath_self
#print axioms manhattanPath_isChain
#print axioms manhattanPath_nodup
#print axioms latticeL1Distance_eq_one_steps
#print axioms manhattanPath_adjacent_steps
#print axioms manhattanPath_destination_not_before_last
end Qatlib.Concepts.FiniteLattice
