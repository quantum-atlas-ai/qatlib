/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.CutWidth
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.BitsTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fifteen-site separated set for testing the row estimate

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace RowWitness

open EndBand

variable {q : ℝ}

/-- Use the fifteen nonzero four-bit strings as labels. -/
def tag : Fin 15 ≃ {x : Bits 4 // x ≠ origin 4} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun x => x = origin 4),
      size_bits,Fintype.card_unique]
    norm_num)

/-- Repeat every label bit at least three times. -/
def copies (x : Bits 4) : Bits 15 := fun j => x ⟨j.val%4,by omega⟩

/-- There remains a copy of each source bit after avoiding any two sites. -/
theorem spare (i j : Fin 15) (k : Fin 4) :
    ∃ t : Fin 15, t ≠ i ∧ t ≠ j ∧ t.val%4 = k.val := by
  let a : Fin 15 := ⟨k.val,by omega⟩
  let b : Fin 15 := ⟨k.val+4,by omega⟩
  let c : Fin 15 := ⟨k.val+8,by omega⟩
  by_cases ha : a ≠ i ∧ a ≠ j
  · exact ⟨a,ha.1,ha.2,by unfold a;dsimp;omega⟩
  by_cases hb : b ≠ i ∧ b ≠ j
  · exact ⟨b,hb.1,hb.2,by unfold b;dsimp;omega⟩
  refine ⟨c,?_,?_,?_⟩ <;> simp only [a,b,c,Ne,Fin.ext_iff] at * <;> omega

/-- Two repeated words agreeing off two coordinates must be identical. -/
theorem identify (x y : Bits 4) (i j : Fin 15)
    (h : ∀ k, k ≠ i → k ≠ j → copies x k = copies y k) : x = y := by
  funext k
  obtain ⟨t,hi,hj,ht⟩ := spare i j k
  have he : (⟨t.val%4,by omega⟩:Fin 4) = k := Fin.ext ht
  simpa only [copies,he] using h t hi hj

/-- Code labels before inserting them into the cost permutation. -/
def target (i : Fin 15) := copies (tag i).val

/-- Distinct labels encode distinct sites. -/
theorem distinct : Function.Injective target := by
  intro i j hij
  exact tag.injective (Subtype.ext (identify _ _ 0 0 fun k _ _ => congrFun hij k))

/-- Single-bit flips of the origin. -/
def unitSite (i : Fin 15) := turn i (origin 15)

/-- The two lists being interchanged are disjoint. -/
theorem separated (i j : Fin 15) : unitSite i ≠ target j := by
  intro h
  apply (tag j).property
  apply identify _ _ i i
  intro k hi _
  change target j k = false
  simp [← h,unitSite,turn,hi,origin]

/-- Every weight-one string is on the first list. -/
theorem unit_of_weight (x : Bits 15) (hx : weight x = 1) : ∃ i, x = unitSite i := by
  have hn : x ≠ origin 15 := by intro h;simp [h,weight_origin] at hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have ht : x i = true := Bool.eq_true_of_not_eq_false hi
  have he := Finset.sum_erase_add (s := Finset.univ) (fun j => (x j).toNat) (Finset.mem_univ i)
  change _ + _ = weight x at he
  rw [ht,hx] at he
  have hz : (∑ j ∈ Finset.univ.erase i, (x j).toNat) = 0 := by simpa using he
  refine ⟨i,?_⟩
  funext j
  by_cases hj : j = i
  · simp [unitSite,turn,hj,ht,origin]
  have h0 : (x j).toNat = 0 := Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _) |>.mp hz j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  cases hj' : x j <;> simp [unitSite,turn,origin,hj,hj'] at h0 ⊢

end RowWitness

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
