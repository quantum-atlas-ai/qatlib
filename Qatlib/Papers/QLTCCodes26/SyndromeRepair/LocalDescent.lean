/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Syndrome repair by local descent

For a finite sequence of two successive cochain differentials, count the nonzero blocks of
a cochain and allow corrections supported in one vertex star. The syndrome repair argument
of [GayJeronimo2026QLTC], Lemma 6.4.1, turns a lower bound on nonzero locally cominimal
cocycles into a correction for every cochain. The vertex-star sizes and the locally
cominimal distance bound enter as hypotheses of this finite block model.

[Versioned source](https://arxiv.org/html/2609.20780v1#S6.SS4)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QLTCCodes26.SyndromeRepair

open scoped Classical

variable {I J K V : Type*}
variable {A : I → Type*} {B : J → Type*} {C : K → Type*}

/-- The set of blocks whose entries are nonzero. -/
noncomputable def blockSupport {D : I → Type*} [Fintype I] [∀ i, Zero (D i)]
    (x : ∀ i, D i) : Finset I :=
  Finset.univ.filter fun i => x i ≠ 0

/-- The number of nonzero blocks in a cochain. -/
noncomputable def blockWeight {D : I → Type*} [Fintype I] [∀ i, Zero (D i)]
    (x : ∀ i, D i) : ℕ :=
  (blockSupport x).card

/-- Zero block weight is equivalent to the cochain being zero. -/
theorem block_weight_eq_zero {D : I → Type*} [Fintype I] [∀ i, Zero (D i)]
    (x : ∀ i, D i) : blockWeight x = 0 ↔ x = 0 := by
  rw [blockWeight, Finset.card_eq_zero]
  simp [blockSupport, Finset.eq_empty_iff_forall_notMem, funext_iff]

/-- A cochain has at most as many occupied blocks as the number of available blocks. -/
theorem block_weight_le_card {D : I → Type*} [Fintype I] [∀ i, Zero (D i)]
    (x : ∀ i, D i) : blockWeight x ≤ Fintype.card I :=
  Finset.card_le_univ (blockSupport x)

/-- The block weight of a sum is at most the sum of its two block weights. -/
theorem block_weight_add_le {D : I → Type*} [Fintype I] [∀ i, AddZeroClass (D i)]
    (x y : ∀ i, D i) : blockWeight (x + y) ≤ blockWeight x + blockWeight y := by
  have hsub : blockSupport (x + y) ⊆ blockSupport x ∪ blockSupport y := by
    intro i hi
    simp only [blockSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Pi.add_apply] at hi ⊢
    by_cases hx : x i = 0
    · right
      intro hy
      exact hi (by simp [hx, hy])
    · exact Or.inl hx
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

variable [Fintype I] [Fintype J] [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable [∀ k, AddCommGroup (C k)]

/-- A cochain is locally cominimal when adding the coboundary of a correction supported
in any single vertex star cannot reduce its block weight. -/
def LocallyCominimal (star : V → Finset I) (δ : (∀ i, A i) →+ (∀ j, B j))
    (z : ∀ j, B j) : Prop :=
  ∀ v y, blockSupport y ⊆ star v → blockWeight z ≤ blockWeight (z + δ y)

/-- Repeated strict descent repairs a cocycle of weight below the locally cominimal
distance threshold. The total block weight charged is at most the largest vertex-star
size times the initial syndrome weight. -/
private theorem correction_of_small_syndrome
    (star : V → Finset I) (δ : (∀ i, A i) →+ (∀ j, B j))
    (d : (∀ j, B j) →+ (∀ k, C k)) (hcomplex : ∀ x, d (δ x) = 0)
    (ℓ : ℕ) (hstar : ∀ v, (star v).card ≤ ℓ) (M : ℝ)
    (hgap : ∀ z, d z = 0 → z ≠ 0 → LocallyCominimal star δ z → M ≤ (blockWeight z : ℝ))
    (n : ℕ) : ∀ z, blockWeight z = n → d z = 0 → (n : ℝ) < M →
      ∃ y, z + δ y = 0 ∧ blockWeight y ≤ ℓ * n := by
  refine Nat.strong_induction_on n ?_
  intro n ih z hn hz hsmall
  by_cases hzero : z = 0
  · exact ⟨0, by simp [hzero], by simp [blockWeight, blockSupport]⟩
  have hlocal : ¬LocallyCominimal star δ z := by
    intro h
    exact (not_le_of_gt hsmall) (by simpa only [hn] using hgap z hz hzero h)
  simp only [LocallyCominimal, not_forall, not_le] at hlocal
  obtain ⟨v, y, hsupport, hdecrease⟩ := hlocal
  have hnext : blockWeight (z + δ y) < n := by simpa only [hn] using hdecrease
  obtain ⟨w, hw, hweight⟩ := ih _ hnext (z + δ y) rfl
    (by simp [hz, hcomplex]) ((Nat.cast_lt.mpr hnext).trans hsmall)
  refine ⟨y + w, ?_, ?_⟩
  · simpa only [map_add, add_assoc] using hw
  · have hy : blockWeight y ≤ ℓ := (Finset.card_le_card hsupport).trans (hstar v)
    calc
      blockWeight (y + w) ≤ blockWeight y + blockWeight w := block_weight_add_le y w
      _ ≤ ℓ + ℓ * blockWeight (z + δ y) := Nat.add_le_add hy hweight
      _ = ℓ * (blockWeight (z + δ y) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ ℓ * n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hnext)

/-- A lower bound `M` on nonzero locally cominimal cocycles yields a correction to the
kernel with the soundness coefficient `min (1 / ℓ) (M / |I|)`. For a small syndrome the
correction comes from local descent. For a large syndrome the full cochain is an admissible
correction. This is the repair inequality of [GayJeronimo2026QLTC], Lemma 6.4.1. -/
theorem repair_cochain [Nonempty I]
    (star : V → Finset I) (δ : (∀ i, A i) →+ (∀ j, B j))
    (d : (∀ j, B j) →+ (∀ k, C k)) (hcomplex : ∀ x, d (δ x) = 0)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hstar : ∀ v, (star v).card ≤ ℓ) (M : ℝ) (hM : 0 < M)
    (hgap : ∀ z, d z = 0 → z ≠ 0 → LocallyCominimal star δ z → M ≤ (blockWeight z : ℝ))
    (x : ∀ i, A i) :
    ∃ y, δ (x + y) = 0 ∧
      min (ℓ : ℝ)⁻¹ (M / Fintype.card I) * (blockWeight y : ℝ) ≤ (blockWeight (δ x) : ℝ) := by
  by_cases hsmall : (blockWeight (δ x) : ℝ) < M
  · obtain ⟨y, hy, hcost⟩ := correction_of_small_syndrome star δ d hcomplex ℓ hstar M hgap
      (blockWeight (δ x)) (δ x) rfl (hcomplex x) hsmall
    refine ⟨y, by simpa only [map_add] using hy, ?_⟩
    have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hcost' : (blockWeight y : ℝ) ≤ (ℓ : ℝ) * (blockWeight (δ x) : ℝ) := by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr hcost
    calc
      _ ≤ (ℓ : ℝ)⁻¹ * (blockWeight y : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) * (blockWeight (δ x) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcost' (inv_nonneg.mpr hℓ'.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hℓ'.ne', one_mul]
  · refine ⟨-x, by simp, ?_⟩
    have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    calc
      _ ≤ (M / Fintype.card I) * (blockWeight (-x) : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ (M / Fintype.card I) * (Fintype.card I : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (block_weight_le_card _))
          (div_nonneg hM.le hcard.le)
      _ = M := div_mul_cancel₀ _ hcard.ne'
      _ ≤ (blockWeight (δ x) : ℝ) := le_of_not_gt hsmall

end Qatlib.Papers.QLTCCodes26.SyndromeRepair
