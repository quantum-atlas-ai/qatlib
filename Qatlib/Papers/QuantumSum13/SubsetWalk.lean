/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.JoinWalk.SortedJoin
public import Qatlib.Concepts.Search.Finding.JoinWalk.LeafSampling
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.TolerantReadout
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Quantum algorithms for subset sum

For [BernsteinJefferyLangeMeurer2013], the finite input space follows the
introduction, the complementary-sum join follows Section 2, and the
containment count and walk cost follow Sections 3–5. The containment calculation
is for a particular represented solution before any list-size filter. The cost
calculation assumes the stated preparation and update costs for the walk.
-/

@[expose] public section

namespace Qatlib.Papers.QuantumSum13.SubsetWalk

open scoped BigOperators
open Qatlib.Concepts.JoinWalk.SortedJoin
open Qatlib.Concepts.JoinWalk.LeafSampling

/-- Smallest integer target in the paper's typical-input interval. -/
noncomputable def targetLower (n : ℕ) : ℤ :=
  ⌈((n : ℝ) / 2 - Real.sqrt n) * (2 : ℝ) ^ (n - 1)⌉

/-- Largest integer target in the paper's typical-input interval. -/
noncomputable def targetUpper (n : ℕ) : ℤ :=
  ⌊((n : ℝ) / 2 + Real.sqrt n) * (2 : ℝ) ^ (n - 1)⌋

/-- The finite product to sample uniformly in the typical-input model. The target
is decoded by adding its index to the integer lower endpoint. -/
abbrev TypicalInput (n : ℕ) (lo hi : ℤ) :=
  (Fin n → Fin (2 ^ n + 1)) × Fin (Int.toNat (hi - lo + 1))

/-- Decode the target index as an integer in the band. -/
def target {n : ℕ} {lo hi : ℤ} (input : TypicalInput n lo hi) : ℤ :=
  lo + (input.2.val : ℤ)

/-- The decoded weights and target obey the inclusive bounds. -/
theorem typicalInput_bounds {n : ℕ} {lo hi : ℤ} (input : TypicalInput n lo hi) :
    (∀ i, (input.1 i).val ≤ 2 ^ n) ∧ lo ≤ target input ∧ target input ≤ hi := by
  have h := input.2.isLt
  simp only [target]
  refine ⟨fun i => Nat.lt_succ_iff.mp (input.1 i).isLt, ?_, ?_⟩ <;> omega

/-- The finite product cardinality for independent uniform sampling. -/
theorem typicalInput_card (n : ℕ) (lo hi : ℤ) :
    Fintype.card (TypicalInput n lo hi) =
      (2 ^ n + 1) ^ n * Int.toNat (hi - lo + 1) := by
  exact uniform_product_card n (2 ^ n + 1) (Int.toNat (hi - lo + 1))

/-- The sum carried by a subset payload. -/
def subsetSum {n : ℕ} (weights : Fin n → ℤ) (indices : Finset (Fin n)) : ℤ :=
  ∑ i ∈ indices, weights i

/-- Splitting the index set yields exactly the equal-key pairs for Section 2. -/
theorem subset_iff_split_match {n : ℕ} (weights : Fin n → ℤ) (s : ℤ)
    (half : Finset (Fin n)) :
    (∃ indices, subsetSum weights indices = s) ↔
      ∃ a ∈ half.powerset, ∃ b ∈ (Finset.univ \ half).powerset,
        subsetSum weights a = s - subsetSum weights b := by
  constructor
  · rintro ⟨indices, hi⟩
    have hdis : Disjoint (indices ∩ half) (indices \ half) :=
      Finset.disjoint_left.mpr (fun _ ha hb =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2)
    have hunion : (indices ∩ half) ∪ (indices \ half) = indices := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hsum : subsetSum weights (indices ∩ half) + subsetSum weights (indices \ half) = s := by
      rw [subsetSum, subsetSum, ← Finset.sum_union hdis, hunion]
      exact hi
    refine ⟨indices ∩ half, Finset.mem_powerset.mpr Finset.inter_subset_right,
      indices \ half, Finset.mem_powerset.mpr ?_, by omega⟩
    exact fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩
  · rintro ⟨a, ha, b, hb, hm⟩
    have hdis : Disjoint a b := Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hb hj)).2 (Finset.mem_powerset.mp ha hi)
    refine ⟨a ∪ b, ?_⟩
    rw [subsetSum, Finset.sum_union hdis]
    change subsetSum weights a + subsetSum weights b = s
    omega

/-- When the sorted tables enumerate the half-subsets, the scan decides subset sum
with at most one comparison round per stored row. -/
theorem sorted_split_decides {n : ℕ} (weights : Fin n → ℤ) (s : ℤ)
    (half : Finset (Fin n)) (left right : List (Finset (Fin n)))
    (hl : ∀ a, a ∈ left ↔ a ⊆ half)
    (hr : ∀ b, b ∈ right ↔ b ⊆ Finset.univ \ half)
    (hls : left.Pairwise (fun a b => subsetSum weights a ≤ subsetSum weights b))
    (hrs : right.Pairwise (fun a b => s - subsetSum weights a ≤ s - subsetSum weights b)) :
    let result := scan (subsetSum weights) (fun b => s - subsetSum weights b)
      (left.length + right.length) left right
    result.2 ≤ left.length + right.length ∧
      (result.1.isSome = true ↔ ∃ indices, subsetSum weights indices = s) := by
  obtain ⟨hcost, hcorrect⟩ :=
    scan_bound_and_complete (subsetSum weights) (fun b => s - subsetSum weights b)
      left right hls hrs
  refine ⟨hcost, hcorrect.trans ?_⟩
  simpa only [ContainsMatch, hl, hr, Finset.mem_powerset] using
    (subset_iff_split_match weights s half).symm

/-- A table of all subsets of one half, with each payload stored once, has
exponential size in the cardinality of that half. -/
theorem subset_table_length {α : Type*} [DecidableEq α] (part : Finset α)
    (rows : List (Finset α)) (hnd : rows.Nodup) (henum : ∀ a, a ∈ rows ↔ a ⊆ part) :
    rows.length = 2 ^ part.card := by
  have hrows : rows.toFinset = part.powerset := by
    ext a
    simp only [List.mem_toFinset, henum, Finset.mem_powerset]
  rw [← List.toFinset_card_of_nodup hnd, hrows, Finset.card_powerset]

/-- The four-list construction enumerates all subsets of a quarter. -/
def quarterLeafWidth (n : ℕ) : ℕ := 2 ^ (n / 4)

/-- The eight-list construction enumerates fixed-weight subsets of a half. -/
def representationLeafWidth (n : ℕ) : ℕ := (n / 2).choose (n / 16)

/-- The relaxed update budget when the walk has twice this many leaf lists. -/
noncomputable def updateBudget (width size : ℝ) (halfLeaves : ℕ) : ℝ :=
  Real.sqrt size * (width / size) ^ halfLeaves

/-- The choice `r = B^(2k/(2k+1))` balances setup and updates in the continuous
cost expression, with four lists at `k = 2` and eight at `k = 4`. -/
theorem balance_updates (t : ℝ) (ht : 0 < t) (k : ℕ) :
    updateBudget (t ^ (2 * k + 1)) (t ^ (2 * k)) k = t ^ (2 * k) := by
  have hratio : t ^ (2 * k + 1) / t ^ (2 * k) = t := by
    rw [pow_succ]
    exact mul_div_cancel_left₀ t (pow_ne_zero _ ht.ne')
  have hsqrt : Real.sqrt (t ^ (2 * k)) = t ^ k := by
    rw [Nat.mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg ht.le _)]
  rw [updateBudget, hratio, hsqrt, ← pow_add, Nat.two_mul]

/-- The Section 2 join scan returns an actual subset witness, never misses a
witness when the supplied sorted tables enumerate both halves, and makes at
most one charged comparison round per stored row. -/
theorem split_scan_witness_and_rounds {n : ℕ} (weights : Fin n → ℤ) (s : ℤ)
    (half : Finset (Fin n)) (left right : List (Finset (Fin n)))
    (hl : ∀ a, a ∈ left ↔ a ⊆ half)
    (hr : ∀ b, b ∈ right ↔ b ⊆ Finset.univ \ half)
    (hls : left.Pairwise (fun a b => subsetSum weights a ≤ subsetSum weights b))
    (hrs : right.Pairwise (fun a b => s - subsetSum weights a ≤ s - subsetSum weights b))
    (hld : left.Nodup) (hrd : right.Nodup) :
    let result := scan (subsetSum weights) (fun b => s - subsetSum weights b)
      (left.length + right.length) left right
    (∀ a b, result.1 = some (a, b) → subsetSum weights (a ∪ b) = s) ∧
      (result.1.isSome = true ↔ ∃ indices, subsetSum weights indices = s) ∧
      result.2 ≤ 2 ^ half.card + 2 ^ (Finset.univ \ half).card := by
  intro result
  obtain ⟨hcost, hcorrect⟩ := sorted_split_decides weights s half left right hl hr hls hrs
  refine ⟨?_, hcorrect, ?_⟩
  · intro a b hab
    obtain ⟨ha, hb, heq⟩ := scan_sound (subsetSum weights) (fun b => s - subsetSum weights b)
      (left.length + right.length) left right hab
    have hdis : Disjoint a b := Finset.disjoint_left.mpr fun i hi hj =>
      (Finset.mem_sdiff.mp ((hr b).mp hb hj)).2 ((hl a).mp ha hi)
    rw [subsetSum, Finset.sum_union hdis]
    change subsetSum weights a + subsetSum weights b = s
    omega
  · calc
      result.2 ≤ left.length + right.length := hcost
      _ = _ := by rw [subset_table_length half left hld hl,
        subset_table_length (Finset.univ \ half) right hrd hr]

/-- The eight independently sampled leaf lists in Section 5 contain a fixed
valid representation with the stated probability before pruning. At the
continuous balancing choice, the relaxed setup plus update charge is twice
the leaf size. This models a fixed retained representation, with actual
quantum walk implementation and pruning analyzed separately. -/
theorem eight_leaf_mass_and_balanced_charge {α : Type*} [DecidableEq α]
    (B r : ℕ) (entries : Fin 8 → Finset α) (entry : Fin 8 → α)
    (hw : ∀ j, (entries j).card = B) (hm : ∀ j, entry j ∈ entries j)
    (hr : 0 < r) (hle : r ≤ B) (t : ℝ) (ht : 0 < t)
    (hB : (B : ℝ) = t ^ 9) (hrsize : (r : ℝ) = t ^ 8) :
    (∏ j : Fin 8, ((((entries j).powersetCard r).filter
      (fun a => entry j ∈ a)).card : ℝ) / (((entries j).powersetCard r).card : ℝ)) =
      ((r : ℝ) / B) ^ 8 ∧
    (r : ℝ) + updateBudget B r 4 = 2 * (r : ℝ) := by
  refine ⟨independent_leaf_mass B r 8 entries entry hw hm hr hle, ?_⟩
  rw [hB, hrsize]
  have hbalance := balance_updates t ht 4
  norm_num at hbalance
  rw [hbalance]
  ring

section Amplification

open Qatlib.Concepts.WalkSearch.MnrsAmplify
open Qatlib.Concepts.WalkSearch.MnrsAmplify

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- A retained eight-leaf representation gives positive marked mass for
the abstract walk in Section 5. The same reflection schedule then gives
a constant Born success probability and a charged setup, update, and
checking budget. The link from containment to the marked subspace assumes
the supplied representation survives the actual list filters. -/
theorem retained_representation_walk_spec {α : Type*} [DecidableEq α]
    (B r : ℕ) (entries : Fin 8 → Finset α) (entry : Fin 8 → α)
    (hw : ∀ j, (entries j).card = B) (hm : ∀ j, entry j ∈ entries j)
    (hr : 0 < r) (hle : r ≤ B)
    (M Rs : Submodule ℂ W) (x : W) (hx : ‖x‖ = 1)
    (hretained : (∏ j : Fin 8, ((((entries j).powersetCard r).filter
      (fun a => entry j ∈ a)).card : ℝ) / (((entries j).powersetCard r).card : ℝ)) ≤
        markedMass M x)
    (R : ℕ → W ≃ₗᵢ[ℂ] W) (rounds : ℕ)
    (hwin : FirstWindow (((r : ℝ) / B) ^ 8) rounds)
    (hschedule : InvariantSchedule M Rs x R (1 / 72) (max rounds 1))
    (costR : ℕ → ℝ) (costMark c₁ c₂ setup U C δ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hU : c₁ ≤ 2 * U / Real.sqrt δ) (hC' : c₂ ≤ C)
    (hcost : ∀ i, 1 ≤ i → i ≤ max rounds 1 → costR i ≤
      c₁ * Real.log (1 / betaAt (1 / 72) i)) (hmark : costMark ≤ c₂) :
    1 / 24 ≤ bornSuccess M (raaUnitary (markedFlip M) R) x (max rounds 1) ∧
      setup + (∑ i ∈ Finset.Icc 1 (max rounds 1), raaCost costR costMark i) ≤
        setup + 99 * (1 / Real.sqrt (((r : ℝ) / B) ^ 8)) * ((1 / Real.sqrt δ) * U + C) := by
  have hB : 0 < B := hr.trans_le hle
  have hratio : (r : ℝ) / B ≤ 1 :=
    (div_le_one (by exact_mod_cast hB)).mpr (by exact_mod_cast hle)
  have hpositive : 0 < ((r : ℝ) / B) ^ 8 := by positivity
  have hprob : ((r : ℝ) / B) ^ 8 ≤ 1 :=
    pow_le_one₀ (by positivity) hratio
  rw [independent_leaf_mass B r 8 entries entry hw hm hr hle] at hretained
  obtain ⟨_, hs, _, hbounds⟩ := abstract_search M Rs x hx R hpositive hprob
    (fun _ => hretained) rounds hwin hschedule costR costMark c₁ c₂ hc₁ hc₂ hcost hmark
  exact ⟨hs (hpositive.trans_le hretained).ne',
    add_le_add le_rfl (hbounds U C δ hδ hC hU hC')⟩

end Amplification

end Qatlib.Papers.QuantumSum13.SubsetWalk
