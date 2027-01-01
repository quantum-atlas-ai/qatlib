/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Ordering a Trotter round using a bounded site multiplicity

Color the enlarged supports and order terms by color. Each color
forms a layer, and the same permutation is repeated every round.
The correlation hypothesis for the resulting approximation must be
checked on this ordered Trotter trajectory.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LayerColoring

open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

variable {N d m : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}

/-- The original Hamiltonian has at most r terms at each physical site. -/
def Incidence (S : Fin m → Finset (Fin N)) (r : ℕ) : Prop :=
  ∀ x, (Finset.univ.filter (fun i => x ∈ S i)).card ≤ r

/-- A palette large enough for one round. -/
def colors (k r d : ℕ) (v : ℝ) : ℕ :=
  k * (2 * ⌊v + v⌋₊ + 1) ^ d * r + 1

private theorem degree {k r : ℕ} (hr : Incidence S r) (hk : ∀ i, (S i).card ≤ k)
    (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (i : Fin m) :
    (Finset.univ.filter (fun j =>
      ¬ Disjoint (neighborhood p (S i) v) (neighborhood p (S j) v))).card < colors k r d v := by
  let near := neighborhood p (S i) (v + v)
  let touching (x : Fin N) := Finset.univ.filter fun j => x ∈ S j
  have h : Finset.univ.filter (fun j =>
      ¬ Disjoint (neighborhood p (S i) v) (neighborhood p (S j) v)) ⊆ near.biUnion touching := by
    intro j hj
    obtain ⟨z,h₁,h₂⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
    obtain ⟨a,ha,hza⟩ := mem_neighborhood.mp h₁
    obtain ⟨b,hb,hzb⟩ := mem_neighborhood.mp h₂
    have ht := triangle (p b) (p z) (p a)
    rw [symmetric (p b) (p z)] at ht
    have hb' : b ∈ near := mem_neighborhood.mpr ⟨a,ha,
      (show (manhattan (p b) (p a) : ℝ) ≤ v + v from
        (Nat.cast_le.mpr ht).trans (by rw [Nat.cast_add]; exact add_le_add hzb hza))⟩
    exact Finset.mem_biUnion.mpr ⟨b,hb',Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  apply Nat.lt_succ_of_le
  calc
    _ ≤ _ := Finset.card_le_card h
    _ ≤ ∑ x ∈ near, (touching x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ near, r := Finset.sum_le_sum fun x _ => hr x
    _ = near.card * r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((neighborhood_card _ _ _).trans
      (Nat.mul_le_mul_right _ (hk i)))

/-- Color any finite subfamily using a strict bound on intersections. -/
theorem greedy {B : ℕ} (hB : 0 < B) (T : Fin m → Finset (Fin N))
    (h : ∀ i, (Finset.univ.filter fun j => ¬ Disjoint (T i) (T j)).card < B)
    (R : Finset (Fin m)) :
    ∃ c : Fin m → Fin B, ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ Disjoint (T i) (T j) → c i ≠ c j := by
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hB⟩,by simp⟩
  | @insert a R ha ih =>
    obtain ⟨c,hc⟩ := ih
    let bad := (Finset.univ.filter fun j => ¬ Disjoint (T a) (T j)).image c
    have hb : bad.card < (Finset.univ : Finset (Fin B)).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact Finset.card_image_le.trans_lt (h a)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
    have hf (i : Fin m) (hi : ¬ Disjoint (T a) (T i)) : z ≠ c i := by
      intro he
      exact hz (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,he.symm⟩)
    refine ⟨Function.update c a z,?_⟩
    intro i hi j hj hij hg
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Function.update_self, Function.update_of_ne hij.symm]
      exact hf _ hg
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Function.update_of_ne hij, Function.update_self]
      exact (hf _ fun hd => hg hd.symm).symm
    have hi' : i ≠ a := fun e => ha (e ▸ hi)
    have hj' : j ≠ a := fun e => ha (e ▸ hj)
    rw [Function.update_of_ne hi', Function.update_of_ne hj']
    exact hc i hi j hj hij hg

/-- There is a permutation for which the gate neighborhoods have
a layer certificate with a number of layers independent of m. -/
theorem order [NeZero m] {k r : ℕ} (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ)
    (hr : Incidence S r) (hk : ∀ i, (S i).card ≤ k) (n : ℕ) :
    ∃ (π : Equiv.Perm (Fin m)) (level : ℕ → ℕ),
      Layered (gates p (S ∘ π) v) (n*m) (n * colors k r d v) level := by
  let B := colors k r d v
  let T (i : Fin m) := neighborhood p (S i) v
  obtain ⟨c,hc⟩ := greedy (B := B) (Nat.succ_pos _) T (degree hr hk p v) Finset.univ
  let π := Tuple.sort c
  let level (t : ℕ) := t / m * B + (c (π (index m t))).val
  have upper (t : ℕ) : level t < (t / m + 1) * B := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left (Fin.isLt _) _
  refine ⟨π,level,?_,?_⟩
  · intro t ht
    have hd := (Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero m)).mpr ht
    exact (upper t).trans_le (Nat.mul_le_mul_right _ hd)
  · intro i j hij _ x hxi hxj
    rcases (Nat.div_le_div_right (c := m) hij.le).eq_or_lt with h | h
    · have hi : index m i < index m j := by
        have he := Nat.mod_add_div i m
        have he' := Nat.mod_add_div j m
        rw [h] at he
        change i % m < j % m
        omega
      have hn := hc _ (Finset.mem_univ (π (index m i))) _ (Finset.mem_univ (π (index m j)))
        (π.injective.ne hi.ne) (Finset.not_disjoint_iff.mpr ⟨x,hxi,hxj⟩)
      have hp : c (π (index m i)) < c (π (index m j)) :=
        lt_of_le_of_ne (Tuple.monotone_sort c hi.le) hn
      unfold level
      rw [h]
      exact Nat.add_lt_add_left hp _
    · exact (upper i).trans_le ((Nat.mul_le_mul_right B h).trans (Nat.le_add_right _ _))

end Qatlib.Papers.QImagTime19.MainResults.LayerColoring
