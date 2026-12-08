/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Directed Euler trails on finite arc sets

A directed graph is given by source and target maps on an arc type, preserving
arc identities for loops and parallel arcs. Equal incoming and outgoing arc
fibres give a successor permutation. Swapping successors combines its orbits
until each nonempty weak component admits a closed trail through all its arcs.
-/

set_option autoImplicit false

open Equiv.Perm

namespace Qatlib.Foundations.GraphDecomp.EulerCover.DirectedTrails

/-- The next position of a positive-length cyclic enumeration. -/
def cyclicNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- The finite rotation permutation realizes cyclic succession. -/
theorem finRotate_eq_cyclicNext {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finRotate n i = cyclicNext hn i := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (i.val + 1 % n) % n = (i.val + 1) % n
  rw [Nat.add_mod_mod]

variable {V E : Type*} (src dst : E → V)

/-- Euler balance counts the incoming and outgoing arc fibres at each vertex. -/
def ArcBalanced : Prop :=
  ∀ v : V, Nat.card {a : E // dst a = v} = Nat.card {a : E // src a = v}

/-- The permutation continues each arc by an arc departing from its head. -/
def Follows (p : Equiv.Perm E) : Prop := ∀ a : E, dst a = src (p a)

/-- Incidence remembers an arc's endpoints, including those of a loop. -/
def ArcIncident (a : E) (v : V) : Prop := src a = v ∨ dst a = v

/-- Two arcs belong to the same weak component if an incidence chain joins them. -/
def ArcWeaklyLinked (a b : E) : Prop :=
  Relation.EqvGen (fun a b => ∃ v, ArcIncident src dst a v ∧ ArcIncident src dst b v) a b

/-- The vertex adjacency obtained by retaining the endpoints of each directed arc. -/
def VertexAdj (u v : V) : Prop := ∃ a : E, src a = u ∧ dst a = v

/-- Any vertex reaches any other along the directed arcs. -/
def ArcStronglyConnected : Prop := ∀ u v : V, Relation.ReflTransGen (VertexAdj src dst) u v

/-- Balancing the fibres is equivalent to decomposing the entire arc set into
directed closed trails, given by the successor permutation's orbits. -/
theorem arc_balanced_iff_cycle_permutation [Finite E] :
    ArcBalanced src dst ↔ ∃ p : Equiv.Perm E, Follows src dst p := by
  constructor
  · intro h
    classical
    let e (v : V) : {a : E // dst a = v} ≃ {a : E // src a = v} :=
      Classical.choice (Finite.card_eq.mp (h v))
    let p := (Equiv.sigmaFiberEquiv dst).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv src))
    refine ⟨p, fun a => ?_⟩
    exact (e (dst a) ⟨a, rfl⟩).property.symm
  · rintro ⟨p, hp⟩ v
    apply Nat.card_congr
    refine {
      toFun := fun a => ⟨p a, (hp a).symm.trans a.property⟩
      invFun := fun b => ⟨p.symm b, (hp (p.symm b)).trans (by simpa using b.property)⟩
      left_inv := fun a => Subtype.ext (p.symm_apply_apply a)
      right_inv := fun b => Subtype.ext (p.apply_symm_apply b) }

/-- A permutation edge generates all the pairs in a permutation orbit. -/
private theorem sameCycle_of_steps [Finite E] {p q : Equiv.Perm E}
    (hstep : ∀ a : E, q.SameCycle a (p a)) {a b : E} (h : p.SameCycle a b) :
    q.SameCycle a b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using (SameCycle.rfl (f := q) (x := a))
  | succ n ih => simpa only [pow_succ', mul_apply] using ih.trans (hstep ((p ^ n) a))

/-- Exchanging successors at two distinct orbits joins their arcs without splitting an orbit. -/
private theorem swap_merges_orbits [Finite E] [DecidableEq E]
    (p : Equiv.Perm E) {a b : E} (hab : ¬ p.SameCycle a b) :
    let q := p * Equiv.swap a b
    q.SameCycle a b ∧ ∀ x y : E, p.SameCycle x y → q.SameCycle x y := by
  let q := p * Equiv.swap a b
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.rfl)
  have hqa : q a = p b := by simp [q]
  have hqb : q b = p a := by simp [q]
  have hwalk : ∃ n : ℕ, (p ^ n) (p a) = a :=
    ((SameCycle.rfl (f := p) (x := a)).apply_left).exists_nat_pow_eq
  let m := Nat.find hwalk
  have heq (n : ℕ) (hn : n ≤ m) : (q ^ n) (p a) = (p ^ n) (p a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n < m := by omega
      have hx : (p ^ n) (p a) ≠ a := Nat.find_min hwalk hn'
      have hy : (p ^ n) (p a) ≠ b := fun h =>
        hab (h ▸ (SameCycle.rfl (f := p) (x := a)).apply_right.pow_right (n := n))
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ih (Nat.le_of_lt hn')]
      simp [Equiv.swap_apply_of_ne_of_ne hx hy]
  have hret : (q ^ m) (p a) = a := (heq m le_rfl).trans (Nat.find_spec hwalk)
  have hjoin : q.SameCycle a b := by
    have h : q.SameCycle (p a) a :=
      ⟨(m : ℤ), by simpa only [zpow_natCast] using hret⟩
    rw [← hqb] at h
    exact h.of_apply_left.symm
  refine ⟨hjoin, fun x y h => sameCycle_of_steps ?_ h⟩
  intro x
  by_cases ha : x = a
  · subst x
    rw [← hqb]
    exact hjoin.apply_right
  by_cases hb : x = b
  · subst x
    rw [← hqa]
    exact hjoin.symm.apply_right
  have hqx : q x = p x := by simp [q, Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [← hqx]
  exact (SameCycle.rfl (f := q) (x := x)).apply_right

/-- If two arcs have the same head, exchanging their successors preserves adjacency. -/
private theorem follows_swap [DecidableEq E] {p : Equiv.Perm E}
    (hp : Follows src dst p) {a b : E} (h : dst a = dst b) :
    Follows src dst (p * Equiv.swap a b) := by
  intro x
  by_cases ha : x = a
  · subst x
    simpa using h.trans (hp b)
  by_cases hb : x = b
  · subst x
    simpa using h.symm.trans (hp a)
  simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using hp x

/-- A balanced graph has a successor permutation whose orbits are precisely the
weak components that contain arcs. Vertices without incident arcs need no trail. -/
theorem arc_balanced_iff_component_cycles [Finite E] :
    ArcBalanced src dst ↔ ∃ p : Equiv.Perm E, Follows src dst p ∧
      ∀ a b : E, p.SameCycle a b ↔ ArcWeaklyLinked src dst a b := by
  classical
  let := Fintype.ofFinite E
  constructor
  · intro h
    obtain ⟨p₀, hp₀⟩ := (arc_balanced_iff_cycle_permutation src dst).mp h
    let good := Finset.univ.filter (Follows src dst)
    let pairs (p : Equiv.Perm E) : Finset (E × E) :=
      Finset.univ.filter (fun x : E × E => p.SameCycle x.1 x.2)
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image good (fun p => (pairs p).card)
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
    have hfollow := (Finset.mem_filter.mp hp).2
    have hhead (a b : E) (hd : dst a = dst b) : p.SameCycle a b := by
      by_contra hab
      let q := p * Equiv.swap a b
      obtain ⟨hjoin, hsub⟩ := swap_merges_orbits p hab
      have hlt : (pairs p).card < (pairs q).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro c hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub _ _ (Finset.mem_filter.mp hc).2⟩
        · intro he
          have hmem : (a, b) ∈ pairs q :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjoin⟩
          rw [← he] at hmem
          exact hab (Finset.mem_filter.mp hmem).2
      exact (not_lt_of_ge (hmax q (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, follows_swap src dst hfollow hd⟩))) hlt
    have htail (a : E) : dst (p.symm a) = src a := by
      simpa using hfollow (p.symm a)
    have hadj (a b : E) (hd : dst a = src b) : p.SameCycle a b :=
      (hhead a (p.symm b) (hd.trans (htail b).symm)).of_symm_apply_right
    refine ⟨p, hfollow, fun a b => ⟨?_, ?_⟩⟩
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero =>
        rw [pow_zero, one_apply]
        exact Relation.EqvGen.refl a
      | succ n ih =>
        let c := (p ^ n) a
        have hlink : ArcWeaklyLinked src dst c (p c) :=
          Relation.EqvGen.rel c (p c) ⟨dst c, Or.inr rfl, Or.inl (hfollow c).symm⟩
        rw [pow_succ', mul_apply]
        exact Relation.EqvGen.trans a c (p c) ih hlink
    · intro h
      induction h with
      | rel x y h =>
        obtain ⟨v, hx, hy⟩ := h
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · have he := (htail x).trans (hx.trans (hy.symm.trans (htail y).symm))
          exact (hhead (p.symm x) (p.symm y) he).of_symm_apply_left.of_symm_apply_right
        · exact (hadj y x (hy.trans hx.symm)).symm
        · exact hadj x y (hx.trans hy.symm)
        · exact hhead x y (hx.trans hy.symm)
      | refl => exact SameCycle.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨p, hp, _⟩
    exact (arc_balanced_iff_cycle_permutation src dst).mpr ⟨p, hp⟩


/-- A directed vertex path joins any arc incident to its first vertex to any arc
incident to its last vertex in the weak incidence relation. -/
private theorem weaklyLinked_of_path {u v : V}
    (h : Relation.ReflTransGen (VertexAdj src dst) u v) {a b : E}
    (ha : ArcIncident src dst a u) (hb : ArcIncident src dst b v) :
    ArcWeaklyLinked src dst a b := by
  induction h generalizing b with
  | refl => exact Relation.EqvGen.rel a b ⟨u, ha, hb⟩
  | @tail w z _ he ih =>
    obtain ⟨c, hs, hd⟩ := he
    exact Relation.EqvGen.trans a c b (ih (Or.inl hs))
      (Relation.EqvGen.rel c b ⟨z, Or.inr hd, hb⟩)

/-- Repeated successor steps give a cyclic enumeration when the orbit is the entire finite set. -/
private theorem cyclic_enumeration [Finite E] [Nonempty E] (p : Equiv.Perm E)
    (hall : ∀ a b : E, p.SameCycle a b) :
    ∃ (n : ℕ) (hn : 0 < n) (c : Fin n ≃ E), ∀ i, p (c i) = c (cyclicNext hn i) := by
  classical
  let := Fintype.ofFinite E
  let a : E := Classical.choice inferInstance
  let S : Finset E := Finset.univ
  have ha : a ∈ S := Finset.mem_univ _
  have hs : p.IsCycleOn (↑S : Set E) := by
    refine ⟨?_, fun _ _ _ _ => hall _ _⟩
    simp [S]
  let c (i : Fin S.card) : E := (p ^ i.val) a
  have hc : Function.Bijective c := by
    constructor
    · intro i j hij
      apply Fin.ext
      exact hs.injOn_pow_apply ha i.isLt j.isLt hij
    · intro b
      obtain ⟨n, hn, he⟩ := hs.exists_pow_eq ha (show b ∈ S from Finset.mem_univ b)
      exact ⟨⟨n, hn⟩, he⟩
  have hn : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  refine ⟨S.card, hn, Equiv.ofBijective c hc, ?_⟩
  intro i
  change p ((p ^ i.val) a) = (p ^ ((i.val + 1) % S.card)) a
  rw [← mul_apply, ← pow_succ']
  by_cases hi : i.val + 1 < S.card
  · rw [Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = S.card := by have := i.isLt; omega
    rw [he, Nat.mod_self, pow_zero]
    exact hs.pow_card_apply ha

/-- Every nonempty weak arc component in a balanced graph has a single directed
closed trail that traverses all arcs of that component exactly once. -/
theorem weak_component_euler_cycle [Finite E] (hb : ArcBalanced src dst) (a : E) :
    ∃ (n : ℕ) (hn : 0 < n) (c : Fin n ≃ {b : E // ArcWeaklyLinked src dst a b}),
      ∀ i, dst (c i) = src (c (cyclicNext hn i)) := by
  obtain ⟨p, hp, ho⟩ := (arc_balanced_iff_component_cycles src dst).mp hb
  let : Nonempty {b : E // ArcWeaklyLinked src dst a b} :=
    ⟨⟨a, Relation.EqvGen.refl a⟩⟩
  have hclosed (b : E) : ArcWeaklyLinked src dst a (p b) ↔ ArcWeaklyLinked src dst a b := by
    rw [← ho, ← ho, sameCycle_apply_right]
  let pc := p.subtypePerm hclosed
  have hcycle (x y : {b : E // ArcWeaklyLinked src dst a b}) : pc.SameCycle x y := by
    apply sameCycle_subtypePerm.mpr
    exact ((ho a x).mpr x.property).symm.trans ((ho a y).mpr y.property)
  obtain ⟨n, hn, c, hc⟩ := cyclic_enumeration pc hcycle
  refine ⟨n, hn, c, fun i => ?_⟩
  rw [hp]
  exact congrArg (fun b : {b : E // ArcWeaklyLinked src dst a b} => src b) (hc i)

/-- A balanced strongly connected directed graph with at least one arc has a
closed trail that traverses every arc exactly once. -/
theorem exists_euler_cycle [Finite E] [Nonempty E] (hsc : ArcStronglyConnected src dst)
    (hb : ArcBalanced src dst) :
    ∃ (n : ℕ) (hn : 0 < n) (c : Fin n ≃ E),
      ∀ i, dst (c i) = src (c (cyclicNext hn i)) := by
  obtain ⟨p, hp, ho⟩ := (arc_balanced_iff_component_cycles src dst).mp hb
  have hall (a b : E) : p.SameCycle a b :=
    (ho a b).mpr (weaklyLinked_of_path src dst (hsc (dst a) (src b)) (Or.inr rfl) (Or.inl rfl))
  obtain ⟨n, hn, c, hc⟩ := cyclic_enumeration p hall
  refine ⟨n, hn, c, fun i => ?_⟩
  rw [hp, hc]

end Qatlib.Foundations.GraphDecomp.EulerCover.DirectedTrails
