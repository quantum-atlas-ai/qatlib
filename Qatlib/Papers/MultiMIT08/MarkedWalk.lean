/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Testing.SubsetSumQuery.Exchange
public import Qatlib.Concepts.Query.Testing.SubsetSumQuery.WalkLedger
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel

/-!
# Marked vertices in multilinear identity testing

[ArvindMukhopadhyay2008] tests an evaluation function on a finite black-box
ring or on an additive subgroup. The relevant polynomial property is
affinity in each individual coordinate for fixed values of the others. A
coordinate on which every slice is zero lies in an affine coset, when such a
coordinate value exists. The matching bound applies to that coset, and
conditioning on a surviving first coordinate proves the product bound.
-/

@[expose] public section

namespace Qatlib.Papers.MultiMIT08.MarkedWalk

open Qatlib.Concepts.SubsetSumQuery.Exchange
open Qatlib.Concepts.SubsetSumQuery.WalkLedger
open scoped BigOperators Classical

variable {A R : Type*} [AddCommGroup A] [AddCommGroup R]

/-- An evaluation oracle is affine in one coordinate when all other
coordinates are fixed. The ring polynomial enters through this property. -/
def SeparatelyAffine {m : ℕ} (f : (Fin m → A) → R) : Prop :=
  ∀ i base, ∃ lin : A →+ R, ∀ x,
    f (Function.update base i x) = lin x + f (Function.update base i 0)

/-- Fixing the head coordinate preserves the separate affinity of the tail. -/
theorem affine_tail {m : ℕ} {f : (Fin (m + 1) → A) → R} (hf : SeparatelyAffine f)
    (x : A) : SeparatelyAffine (fun tail => f (Fin.cons x tail)) := by
  intro i base
  obtain ⟨lin, hlin⟩ := hf i.succ (Fin.cons x base)
  have hup (a : A) :
      Function.update (Fin.cons (α := fun _ => A) x base) i.succ a =
        Fin.cons x (Function.update base i a) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Function.update_of_ne, Ne.symm (Fin.succ_ne_zero i)]
    · by_cases h : j = i
      · subst j
        simp
      · have hs : j.succ ≠ i.succ := fun e => h (Fin.succ_injective _ e)
        simp [Function.update_of_ne, h, hs]
  exact ⟨lin, fun a => by simpa only [hup] using hlin a⟩

/-- Fixing the tail yields an affine function of the head. -/
theorem affine_head {m : ℕ} {f : (Fin (m + 1) → A) → R} (hf : SeparatelyAffine f)
    (tail : Fin m → A) :
    ∃ lin : A →+ R, ∀ x, f (Fin.cons x tail) = lin x + f (Fin.cons 0 tail) := by
  obtain ⟨lin, hlin⟩ := hf 0 (Fin.cons 0 tail)
  have hup (a : A) :
      Function.update (Fin.cons (α := fun _ => A) 0 tail) 0 a = Fin.cons a tail := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [Function.update_of_ne, Fin.succ_ne_zero]
  exact ⟨lin, fun a => by simpa only [hup] using hlin a⟩

/-- The directions annihilated by every fixed-tail additive part. -/
def commonKernel {m : ℕ} (lin : (Fin m → A) → A →+ R) : AddSubgroup A where
  carrier := {x | ∀ tail, lin tail x = 0}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy tail => by rw [map_add, hx tail, hy tail, add_zero]
  neg_mem' := fun hx tail => by rw [map_neg, hx tail, neg_zero]

/-- With a zero-slice pivot, all zero slices form its translate of the
common kernel. This includes the singleton-coset case. -/
theorem dead_slice_iff {m : ℕ} {f : (Fin (m + 1) → A) → R}
    (lin : (Fin m → A) → A →+ R)
    (hlin : ∀ tail x, f (Fin.cons x tail) = lin tail x + f (Fin.cons 0 tail))
    (pivot x : A) (hp : ∀ tail, f (Fin.cons pivot tail) = 0) :
    (∀ tail, f (Fin.cons x tail) = 0) ↔ x - pivot ∈ commonKernel lin := by
  change (∀ tail, f (Fin.cons x tail) = 0) ↔ ∀ tail, lin tail (x - pivot) = 0
  have heq (tail : Fin m → A) : f (Fin.cons x tail) = lin tail (x - pivot) := by
    have h := hp tail
    rw [hlin tail pivot] at h
    have hbase : f (Fin.cons 0 tail) = -lin tail pivot := by
      calc
        _ = lin tail pivot + f (Fin.cons 0 tail) - lin tail pivot := by abel
        _ = _ := by rw [h, zero_sub]
    rw [hlin tail x, hbase, map_sub, sub_eq_add_neg]
  simp only [heq]

/-- Minimum number of live head slices, with multiplicity by vertex, for a
nonzero evaluation. The generator at index `z` is the zero element. -/
theorem live_head_card {m k l : ℕ} (gen : Fin k → A) (z : Fin k) (hz : gen z = 0)
    (hgen : AddSubgroup.closure (Set.range gen) = ⊤) (hl : 0 < l) (hk : l < k)
    {f : (Fin (m + 1) → A) → R} (hf : SeparatelyAffine f) (hn : ∃ x, f x ≠ 0) :
    (k - 2).choose (l - 1) ≤
      ((vertices k l).filter (fun u => ∃ tail, f (Fin.cons (value gen u) tail) ≠ 0)).card := by
  classical
  by_cases hp : ∃ pivot, ∀ tail, f (Fin.cons pivot tail) = 0
  · obtain ⟨pivot, hp⟩ := hp
    choose lin hlin using affine_head hf
    have ho : ∃ j, gen j ∉ commonKernel lin := by
      by_contra! h
      have hle : AddSubgroup.closure (Set.range gen) ≤ commonKernel lin :=
        (AddSubgroup.closure_le _).mpr (by rintro _ ⟨j, rfl⟩; exact h j)
      rw [hgen] at hle
      obtain ⟨x, hx⟩ := hn
      have hall : x 0 - pivot ∈ commonKernel lin := hle (by simp)
      have hzero := (dead_slice_iff lin hlin pivot (x 0) hp).mpr hall (fun j => x j.succ)
      have hex : Fin.cons (x 0) (fun j => x j.succ) = x := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      exact hx (hex ▸ hzero)
    obtain ⟨j, hj⟩ := ho
    have hne : z ≠ j := by
      intro h
      subst j
      exact hj (by rw [hz]; exact (commonKernel lin).zero_mem)
    have he := coset_escape_card gen (commonKernel lin) pivot hz hj (l := l)
    rw [oriented_card hne hl] at he
    simpa only [← dead_slice_iff lin hlin pivot _ hp, not_forall, not_not] using he
  · have live (a : A) : ∃ tail, f (Fin.cons a tail) ≠ 0 := by
      by_contra! h
      exact hp ⟨a, h⟩
    have hj : ∃ j : Fin k, j ≠ z := by
      let t : Fin k := ⟨0, by omega⟩
      by_cases ht : t ≠ z
      · exact ⟨t, ht⟩
      · exact ⟨⟨1, by omega⟩, by
          intro h
          have he := congrArg Fin.val (h.trans (not_ne_iff.mp ht).symm)
          simp [t] at he⟩
    obtain ⟨j, hj⟩ := hj
    rw [← oriented_card hj.symm hl]
    apply Finset.card_le_card
    intro u hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, live _⟩

/-- The marked fraction under independently chosen uniform Johnson vertices.
Repeating the mean counts vertices, including vertices of equal cached sum. -/
noncomputable def markedMass {k l : ℕ} (gen : Fin k → A) :
    (m : ℕ) → ((Fin m → A) → R) → ℝ
  | 0, f => if f Fin.elim0 = 0 then 0 else 1
  | m + 1, f =>
    (∑ u ∈ vertices k l, markedMass (l := l) gen m (fun tail => f (Fin.cons (value gen u) tail))) /
      ((vertices k l).card : ℝ)

/-- Every marked fraction is nonnegative. -/
theorem markedMass_nonneg {k l : ℕ} (gen : Fin k → A) (m : ℕ) (f : (Fin m → A) → R) :
    0 ≤ markedMass (l := l) gen m f := by
  induction m with
  | zero =>
    classical
    rw [markedMass]
    split <;> simp
  | succ m ih =>
    rw [markedMass]
    exact div_nonneg (Finset.sum_nonneg (fun u _ => ih _)) (Nat.cast_nonneg _)

/-- Lemma 3.5. A nonzero separately affine evaluation has marked fraction
at least the one-coordinate matching fraction to the power `m`. -/
theorem markedMass_ge {k l : ℕ} (gen : Fin k → A) (z : Fin k) (hz : gen z = 0)
    (hgen : AddSubgroup.closure (Set.range gen) = ⊤) (hl : 0 < l) (hk : l < k)
    (m : ℕ) (f : (Fin m → A) → R) (hf : SeparatelyAffine f) (hn : ∃ x, f x ≠ 0) :
    ((l : ℝ) * ((k : ℝ) - l) / ((k : ℝ) * ((k : ℝ) - 1))) ^ m ≤
      markedMass (l := l) gen m f := by
  classical
  let eps : ℝ := ((k - 2).choose (l - 1) : ℝ) / (k.choose l : ℝ)
  rw [← matching_fraction hl hk]
  change eps ^ m ≤ _
  have hcard : (vertices k l).card = k.choose l := by
    simp [vertices, Finset.card_powersetCard]
  have hnV : 0 < ((vertices k l).card : ℝ) := by
    rw [hcard]
    exact_mod_cast Nat.choose_pos hk.le
  have heps : 0 ≤ eps := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    have he : x = Fin.elim0 := funext (fun j => Fin.elim0 j)
    rw [he] at hx
    simp [markedMass, hx]
  | succ m ih =>
    let live (u : Finset (Fin k)) := ∃ tail, f (Fin.cons (value gen u) tail) ≠ 0
    have hcount : (k - 2).choose (l - 1) ≤ ((vertices k l).filter live).card :=
      live_head_card gen z hz hgen hl hk hf hn
    have hsum := Finset.sum_le_sum (s := vertices k l)
      (f := fun u => if live u then eps ^ m else 0)
      (g := fun u => markedMass (l := l) gen m (fun tail => f (Fin.cons (value gen u) tail)))
      (fun u _ => by
        by_cases h : live u
        · simpa only [ite_eq_left h] using ih _ (affine_tail hf (value gen u)) h
        · simpa only [ite_eq_right h] using markedMass_nonneg (l := l) gen m
            (fun tail => f (Fin.cons (value gen u) tail)))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [markedMass, pow_succ]
    calc
      eps ^ m * eps = ((k - 2).choose (l - 1) : ℝ) * eps ^ m /
          ((vertices k l).card : ℝ) := by
        change eps ^ m * (((k - 2).choose (l - 1) : ℝ) / (k.choose l : ℝ)) = _
        rw [hcard, ← mul_div_assoc, mul_comm (eps ^ m)]
      _ ≤ _ := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg heps _)).trans hsum)
        hnV.le

/-- With a supplied quantum walk slot guarantee, the marked-mass bound
separates ring and evaluation query counts. The guarantee supplies the
coherent implementation, a positive product gap, and a constant factor. -/
theorem query_bounds {k l m s t : ℕ} (gen : Fin k → A) (z : Fin k) (hz : gen z = 0)
    (hgen : AddSubgroup.closure (Set.range gen) = ⊤) (hl : 0 < l) (hk : l < k)
    (f : (Fin m → A) → R) (hf : SeparatelyAffine f) (hn : ∃ x, f x ≠ 0)
    (gap factor : ℝ) (hgap : 0 < gap) (hfactor : 0 ≤ factor)
    (hs : (s : ℝ) ≤ factor / Real.sqrt (gap * markedMass (l := l) gen m f))
    (ht : (t : ℝ) ≤ factor / Real.sqrt (gap * markedMass (l := l) gen m f)) :
    let p := (l : ℝ) * ((k : ℝ) - l) / ((k : ℝ) * ((k : ℝ) - 1))
    let budget := factor / Real.sqrt (gap * p ^ m)
    ((walkBill m l s t).ringCalls : ℝ) ≤ (m * (l - 1) : ℕ) + 2 * m * budget ∧
      ((walkBill m l s t).evaluationCalls : ℝ) ≤ budget := by
  dsimp only
  let p := (l : ℝ) * ((k : ℝ) - l) / ((k : ℝ) * ((k : ℝ) - 1))
  have hkl : (l : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos (mul_pos (by exact_mod_cast hl) (sub_pos.mpr hkl))
      (mul_pos (zero_lt_one.trans hk1) (sub_pos.mpr hk1))
  have hm := markedMass_ge gen z hz hgen hl hk m f hf hn
  have hd : factor / Real.sqrt (gap * markedMass (l := l) gen m f) ≤
      factor / Real.sqrt (gap * p ^ m) :=
    div_le_div_of_nonneg_left hfactor (Real.sqrt_pos.2 (mul_pos hgap (pow_pos hp _)))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm hgap.le))
  refine ⟨?_, ht.trans hd⟩
  have hmul := mul_le_mul_of_nonneg_left (hs.trans hd) (show 0 ≤ (2 : ℝ) * m by positivity)
  simpa [walkBill, mul_comm (s : ℝ)] using
    add_le_add_left hmul ((m : ℝ) * ((l - 1 : ℕ) : ℝ))

end Qatlib.Papers.MultiMIT08.MarkedWalk
