/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic

/-!
# Uniform mass and influences of tribes

[Turturean2026], §9.1, pp. 55–56. Indexing a coordinate by (block, position) gives
m disjoint blocks of width w. Each input has the uniform weight on the full wm-bit cube.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness

open scoped Classical BigOperators

/-- One tribe contains w sign bits, with false encoding a positive sign. -/
abbrev TribeBlock (w : ℕ) := Fin w → Bool

/-- A full input assigns one block to each of the m tribes. -/
abbrev TribeInput (w m : ℕ) := Fin m → TribeBlock w

/-- A tribe is satisfied when all its signs are positive. -/
def positiveBlock (w : ℕ) : TribeBlock w := fun _ => false

/-- The tribes function accepts if any one of the specified blocks is all-positive. -/
def HasTribe {w m : ℕ} (x : TribeInput w m) : Prop := ∃ t, x t = positiveBlock w

/-- Probability of an event under uniform finite counting. -/
noncomputable def finiteMass {X : Type} [Fintype X] (P : X → Prop) : ℝ :=
  (∑ x, if P x then (1:ℝ) else 0) / Fintype.card X

private theorem mass_product {w m : ℕ} (P : Fin m → TribeBlock w → Prop) :
    finiteMass (fun x : TribeInput w m => ∀ i, P i (x i)) = ∏ i, finiteMass (P i) := by
  have hpoint (x : TribeInput w m) :
      (if ∀ i, P i (x i) then (1:ℝ) else 0) = ∏ i, if P i (x i) then 1 else 0 := by
    by_cases h : ∀ i, P i (x i)
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  calc
    _ = (∑ x : TribeInput w m, ∏ i, if P i (x i) then (1:ℝ) else 0) /
        Fintype.card (TribeInput w m) := by
      apply congrArg (fun r : ℝ => r / Fintype.card (TribeInput w m))
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ i, P i (x i) <;> simpa only [h, ite_true, ite_false] using hpoint x
    _ = _ := by
      unfold finiteMass
      rw [← Fintype.prod_sum (fun (i : Fin m) (y : TribeBlock w) =>
        if P i y then (1 : ℝ) else 0), Finset.prod_div_distrib]
      simp [TribeInput, TribeBlock]

private theorem finiteMass_card {X : Type} [Fintype X] (P : X → Prop) :
    finiteMass P = (((Finset.univ.filter P).card : ℝ) / Fintype.card X) := by
  unfold finiteMass
  rw [Finset.sum_boole]

private theorem block_reject_mass (w : ℕ) :
    finiteMass (fun x : TribeBlock w => x ≠ positiveBlock w) = 1-1/(2:ℝ)^w := by
  have hs (inst : DecidablePred (fun x : TribeBlock w => x ≠ positiveBlock w)) :
      @Finset.filter _ (fun x : TribeBlock w => x ≠ positiveBlock w) inst Finset.univ =
      Finset.univ.erase (positiveBlock w) := by ext x; simp
  rw [finiteMass_card,hs,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  have hpos : 1 ≤ Fintype.card (TribeBlock w) := Fintype.card_pos
  rw [Nat.cast_sub hpos]
  simp [TribeBlock, sub_div]

/-- Independent blocks give the exact mass of the zero fiber, including empty families. -/
theorem tribes_zero_probability (w m : ℕ) :
    finiteMass (fun x : TribeInput w m => ¬HasTribe x) = (1-1/(2:ℝ)^w)^m := by
  have he : (fun x : TribeInput w m => ¬HasTribe x) =
      (fun x => ∀ t, x t ≠ positiveBlock w) := by funext x; simp [HasTribe]
  rw [he, mass_product (w := w) (m := m) (fun _ x => x ≠ positiveBlock w)]
  simp [block_reject_mass]

/-- Toggle one selected sign in a single block. -/
def toggleBlock {w : ℕ} (j : Fin w) (s : TribeBlock w) : TribeBlock w :=
  Function.update s j (!(s j))

/-- Toggle one of the wm sign bits of a tribes input. -/
def toggleTribe {w m : ℕ} (t : Fin m) (j : Fin w) (x : TribeInput w m) : TribeInput w m :=
  Function.update x t (toggleBlock j (x t))

private theorem toggleBlock_involutive {w : ℕ} (j : Fin w) : Function.Involutive (toggleBlock j) := by
  intro s
  funext i
  by_cases h : i=j <;> simp [toggleBlock, Function.update, h]

private theorem flipped_ne_positive {w : ℕ} (j : Fin w) :
    toggleBlock j (positiveBlock w) ≠ positiveBlock w := by
  intro h
  have he := congrFun h j
  simp [toggleBlock, positiveBlock] at he

private theorem flip_eq_positive_iff {w : ℕ} (j : Fin w) (s : TribeBlock w) :
    toggleBlock j s = positiveBlock w ↔ s = toggleBlock j (positiveBlock w) := by
  constructor
  · intro h
    have h' := congrArg (toggleBlock j) h
    simpa only [toggleBlock_involutive j s] using h'
  · rintro rfl; exact toggleBlock_involutive j _

/-- Flipping bit (t,j) is pivotal precisely if the other tribes reject and the chosen block is
one of the two patterns with all other coordinates positive. -/
theorem tribes_pivotal_iff {w m : ℕ} (t : Fin m) (j : Fin w) (x : TribeInput w m) :
    (¬(HasTribe x ↔ HasTribe (toggleTribe t j x))) ↔
    ∀ i, if i=t then (x i = positiveBlock w ∨ x i = toggleBlock j (positiveBlock w))
      else x i ≠ positiveBlock w := by
  classical
  by_cases hother : ∃ i, i≠t ∧ x i = positiveBlock w
  · obtain ⟨i, hit, hi⟩ := hother
    have ha : HasTribe x := ⟨i,hi⟩
    have hb : HasTribe (toggleTribe t j x) :=
      ⟨i, by simpa [toggleTribe, Function.update_of_ne hit] using hi⟩
    simp only [ha, hb, iff_self, not_true_eq_false, false_iff]
    exact fun hall => (by simpa [hit] using hall i : x i ≠ positiveBlock w) hi
  · have hno (i : Fin m) (hi : i≠t) : x i ≠ positiveBlock w :=
      fun h => hother ⟨i,hi,h⟩
    have ha : HasTribe x ↔ x t = positiveBlock w := by
      constructor
      · rintro ⟨i,hi⟩
        by_cases h:i=t
        · simpa [h] using hi
        · exact (hno i h hi).elim
      · exact fun h => ⟨t,h⟩
    have hb : HasTribe (toggleTribe t j x) ↔ x t = toggleBlock j (positiveBlock w) := by
      constructor
      · rintro ⟨i,hi⟩
        by_cases h:i=t
        · subst i; apply (flip_eq_positive_iff j _).mp; simpa [toggleTribe] using hi
        · exact (hno i h (by simpa [toggleTribe, Function.update_of_ne h] using hi)).elim
      · intro h
        exact ⟨t, by simpa [toggleTribe] using (flip_eq_positive_iff j _).mpr h⟩
    rw [ha,hb]
    have disjoint : ¬(x t = positiveBlock w ∧ x t = toggleBlock j (positiveBlock w)) :=
      fun h => flipped_ne_positive j (h.2.symm.trans h.1)
    constructor
    · intro hd i
      by_cases h:i=t
      · subst i; simp only [ite_true]; tauto
      · simpa [h] using hno i h
    · intro h
      have ht := h t
      simp only [ite_true] at ht
      tauto

private theorem focal_mass {w : ℕ} (j : Fin w) :
    finiteMass (fun s : TribeBlock w =>
      s = positiveBlock w ∨ s = toggleBlock j (positiveBlock w)) = 2/(2:ℝ)^w := by
  have hf := flipped_ne_positive j
  have hs (inst : DecidablePred (fun x : TribeBlock w =>
      x = positiveBlock w ∨ x = toggleBlock j (positiveBlock w))) :
      @Finset.filter _ (fun x : TribeBlock w => x = positiveBlock w ∨ x = toggleBlock j (positiveBlock w))
        inst Finset.univ =
      {positiveBlock w, toggleBlock j (positiveBlock w)} := by ext x; simp
  rw [finiteMass_card,hs]
  simp [TribeBlock,Ne.symm hf]

/-- Every coordinate has the same exact influence on m disjoint tribes of width w. -/
theorem tribes_flip_probability {w m : ℕ} (t : Fin m) (j : Fin w) :
    finiteMass (fun x : TribeInput w m => ¬(HasTribe x ↔ HasTribe (toggleTribe t j x))) =
      (2/(2:ℝ)^w)*(1-1/(2:ℝ)^w)^(m-1) := by
  let P := fun (i : Fin m) (s : TribeBlock w) =>
    if i=t then (s=positiveBlock w ∨ s=toggleBlock j (positiveBlock w)) else s≠positiveBlock w
  have he : (fun x : TribeInput w m => ¬(HasTribe x ↔ HasTribe (toggleTribe t j x))) =
      (fun x => ∀ i, P i (x i)) :=
    funext (fun x => propext (tribes_pivotal_iff t j x))
  rw [he, mass_product, ← Finset.mul_prod_erase Finset.univ (fun i => finiteMass (P i)) (Finset.mem_univ t)]
  have ht : finiteMass (P t) = 2/(2:ℝ)^w := by simpa [P] using focal_mass j
  rw [ht]
  congr 1
  calc
    _ = ∏ _i ∈ Finset.univ.erase t, (1-1/(2:ℝ)^w) := by
      apply Finset.prod_congr rfl
      intro i hi
      simpa [P,Finset.ne_of_mem_erase hi] using block_reject_mass w
    _ = _ := by simp

/-- For m=2^w the flip probability never exceeds two divided by the number of blocks. -/
theorem tribes_influence_upper {w : ℕ} (t : Fin (2^w)) (j : Fin w) :
    finiteMass (fun x : TribeInput w (2^w) => ¬(HasTribe x ↔ HasTribe (toggleTribe t j x))) ≤
      2 / (2:ℝ)^w := by
  rw [tribes_flip_probability]
  have h : (1:ℝ) ≤ 2^w := one_le_pow₀ (by norm_num)
  have hx : 0 ≤ 1-1/(2:ℝ)^w := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h
    linarith
  have hp : (1 - 1 / (2 : ℝ)^w)^(2^w-1) ≤ 1 :=
    pow_le_one₀ hx (by linarith [show (0:ℝ) ≤ 1 / (2:ℝ)^w by positivity])
  simpa using mul_le_mul_of_nonneg_left hp (show 0 ≤ 2/(2:ℝ)^w by positivity)

end Qatlib.Papers.Influence26.Sharpness
