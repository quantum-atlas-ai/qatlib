/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch96.MainResults.MultipleSolutions
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Isolating one of several marked addresses

Section 8.3(ii) of [Grover1996] points to random perturbations and cites the
isolation technique of Mulmuley, Vazirani and Vazirani. Assign each bit an
independent weight in `{1,…,q}` and sum the weights of the set bits. For any
nonempty marked set, the probability that the minimum is not unique is at most
`n / q`. The objective can be tested one weight level at a time.

The probability here is over the perturbation. It is separate from the Born
probability of finding the isolated solution, conditional on its level.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch96.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SearchStopping.KnownCount
open scoped Classical

variable {n q : ℕ}

/-- The weight of an address, with independent bit weights drawn from one through `q`. -/
def addressWeight (w : Fin n → Fin q) (x : Reg n) : ℕ :=
  ∑ i, if x i then (w i).val + 1 else 0

/-- The marked addresses tied at the least perturbed weight. -/
noncomputable def lightestMarks (A : Finset (Reg n)) (w : Fin n → Fin q) : Finset (Reg n) :=
  A.filter fun x => ∀ y ∈ A, addressWeight w x ≤ addressWeight w y

private def TiedAt (A : Finset (Reg n)) (i : Fin n) (w : Fin n → Fin q) : Prop :=
  (∃ x ∈ lightestMarks A w, x i = true) ∧ ∃ y ∈ lightestMarks A w, y i = false

private theorem weight_change {w v : Fin n → Fin q} {i : Fin n}
    (he : ∀ j, j ≠ i → w j = v j) (x : Reg n) :
    addressWeight w x + (if x i then (v i).val + 1 else 0) =
      addressWeight v x + (if x i then (w i).val + 1 else 0) := by
  let f (u : Fin n → Fin q) (j : Fin n) := if x j then (u j).val + 1 else 0
  have hsum : ∑ j ∈ Finset.univ.erase i, f w j = ∑ j ∈ Finset.univ.erase i, f v j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, he j (Finset.mem_erase.mp hj).1]
  change (∑ j, f w j) + f v i = (∑ j, f v j) + f w i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (f v) (Finset.mem_univ i), hsum, Nat.add_right_comm]

private theorem tie_weight_le {A : Finset (Reg n)} {i : Fin n} {w v : Fin n → Fin q}
    (he : ∀ j, j ≠ i → w j = v j) (hw : TiedAt A i w) (hv : TiedAt A i v) :
    w i ≤ v i := by
  obtain ⟨x, hx, hxi⟩ := hw.1
  obtain ⟨y, hy, hyi⟩ := hv.2
  obtain ⟨hxa, hxm⟩ := Finset.mem_filter.mp hx
  obtain ⟨hya, hym⟩ := Finset.mem_filter.mp hy
  have hxy := hxm y hya
  have hyx := hym x hxa
  have hx' := weight_change he x
  have hy' := weight_change he y
  simp only [hxi, hyi, Bool.false_eq_true, ↓reduceIte, add_zero] at hx' hy'
  exact Fin.le_iff_val_le_val.mpr (by omega)

/-- With every other weight fixed, at most one value of the remaining weight
can tie two minimizers that differ in the corresponding bit. -/
private theorem tie_card (A : Finset (Reg n)) (i : Fin n) (q : ℕ) :
    (Finset.univ.filter (TiedAt A i (q := q))).card * q ≤ q ^ n := by
  let replace (p : {w : Fin n → Fin q // TiedAt A i w} × Fin q) :=
    Function.update p.1.val i p.2
  have hinj : Function.Injective replace := by
    rintro ⟨⟨w,hw⟩,a⟩ ⟨⟨v,hv⟩,b⟩ h
    change Function.update w i a = Function.update v i b at h
    have hab : a = b := by simpa using congrFun h i
    have he (j : Fin n) (hj : j ≠ i) : w j = v j := by
      simpa only [Function.update_of_ne hj] using congrFun h j
    have hwv : w = v := by
      funext j
      by_cases hj : j = i
      · subst j
        exact le_antisymm (tie_weight_le he hw hv)
          (tie_weight_le (fun k hk => (he k hk).symm) hv hw)
      · exact he j hj
    subst v
    subst b
    rfl
  simpa only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
    using Fintype.card_le_of_injective replace hinj

private theorem tied_of_multiple (A : Finset (Reg n)) (w : Fin n → Fin q)
    (h : 1 < (lightestMarks A w).card) : ∃ i, TiedAt A i w := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun he => hne (funext he))
  refine ⟨i, ?_⟩
  cases hxi : x i <;> cases hyi : y i
  · exact (hi (hxi.trans hyi.symm)).elim
  · exact ⟨⟨y, hy, hyi⟩, x, hx, hxi⟩
  · exact ⟨⟨x, hx, hxi⟩, y, hy, hyi⟩
  · exact (hi (hxi.trans hyi.symm)).elim

/-- Counting all `q^n` weight assignments, the number that leave a tie times
`q` is at most `n * q^n`. No independence hypothesis on the marked bits is needed. -/
theorem tied_assignments_bound (A : Finset (Reg n)) (q : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Fin q => 1 < (lightestMarks A w).card)).card * q ≤
      n * q ^ n := by
  let bad (i : Fin n) := Finset.univ.filter (TiedAt A i (q := q))
  have hsub : (Finset.univ.filter fun w : Fin n → Fin q => 1 < (lightestMarks A w).card) ⊆
      Finset.univ.biUnion bad := by
    intro w hw
    obtain ⟨i, hi⟩ := tied_of_multiple A w (Finset.mem_filter.mp hw).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  calc
    _ ≤ (∑ i, (bad i).card) * q := Nat.mul_le_mul_right q
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ i, (bad i).card * q := Finset.sum_mul _ _ _
    _ ≤ ∑ _i : Fin n, q ^ n := Finset.sum_le_sum fun i _ => tie_card A i q
    _ = _ := by simp

/-- For a nonempty marked set, uniform independent weights isolate a unique
minimum with probability at least `1 - n / q`. -/
theorem random_isolation_probability (A : Finset (Reg n)) (hA : A.Nonempty)
    (q : ℕ) (hq : 0 < q) :
    1 - (n : ℝ) / q ≤
      ((Finset.univ.filter (fun w : Fin n → Fin q => (lightestMarks A w).card = 1)).card : ℝ) /
        (q : ℝ) ^ n := by
  have htotal := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun w : Fin n → Fin q => (lightestMarks A w).card = 1)
  have he : (Finset.univ.filter fun w : Fin n → Fin q => ¬(lightestMarks A w).card = 1) =
      (Finset.univ.filter fun w : Fin n → Fin q => 1 < (lightestMarks A w).card) := by
    ext w
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image (addressWeight w) hA
    have hpos : 0 < (lightestMarks A w).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hmin⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [he, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htotal
  have hbad := tied_assignments_bound A q
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hb : ((Finset.univ.filter
      (fun w : Fin n → Fin q => 1 < (lightestMarks A w).card)).card : ℝ) /
        (q : ℝ) ^ n ≤ (n : ℝ) / q := by
    rw [div_le_div_iff₀ (by positivity) hr]
    exact_mod_cast hbad
  have hsum := congrArg (fun a : ℕ => (a : ℝ)) htotal
  push_cast at hsum
  apply le_trans (sub_le_sub_left hb 1)
  rw [sub_le_iff_le_add, ← add_div, hsum, div_self (by positivity)]

end Qatlib.Papers.GroverSearch96.MainResults
