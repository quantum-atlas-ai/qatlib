/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.ExactDegreeFourthComparison
import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.MaxonomialRestriction

@[expose] public section

/-!
# Decision trees from maximum-degree monomials

A round queries all variables of a maximum-degree monomial of the current
restriction. Every disjoint sensitive-block family of a continuation can be
clipped to the unqueried coordinates and enlarged by a sensitive block inside
the queried monomial. This gives the degree times block sensitivity bound of
Midrijanis, used on p. 2 of [AaronsonBenDavidKothariRaoTal2020].
-/

set_option autoImplicit false

open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.ExactDegreeFourthComparison

namespace Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n : ℕ}

/-- Clipping a maximum restricted family and adjoining one new block inside the queried set
gives a strictly larger sensitive family at the corresponding unrestricted input. -/
private theorem maxonomial_block_sensitivity_at_lt (f : (Fin n → Bool) → Bool)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hcoef : mobiusCoef f S ≠ 0)
    (hdegree : S.card = mobiusDegree f) (a y : Fin n → Bool) :
    blockSensitivityAt (fun x => f (combine S a x)) y <
      blockSensitivityAt f (combine S a y) := by
  classical
  let g := fun x => f (combine S a x)
  let candidates := Finset.univ.filter fun F : Finset (Finset (Fin n)) =>
    (∀ B ∈ F, BlockSensitive g y B) ∧
      ∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ≠ B₂ → B₁ ∩ B₂ = ∅
  have hnonempty : candidates.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨family, hfamily, hcard⟩ :=
    Finset.exists_mem_eq_sup candidates hnonempty Finset.card
  obtain ⟨hsensitive, hdisjoint⟩ := (Finset.mem_filter.mp hfamily).2
  obtain ⟨newBlock, hnewSub, hnew⟩ :=
    maxonomial_sensitive_at f hne hcoef hdegree (combine S a y)
  have hclip (B : Finset (Fin n)) (hB : B ∈ family) :
      BlockSensitive f (combine S a y) (B \ S) := by
    have h : f (combine S a y) ≠ f (combine S a (flipBlock y B)) := hsensitive B hB
    rwa [combine_flipBlock] at h
  have hclipInj : Set.InjOn (fun B : Finset (Fin n) => B \ S) ↑family := by
    intro A hA B hB hAB
    by_contra hneAB
    have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (hdisjoint A hA B hB hneAB)
    obtain ⟨i, hi⟩ := BlockSensitive_nonempty (hclip A hA)
    have hi' : i ∈ B \ S := by
      change A \ S = B \ S at hAB
      rwa [← hAB]
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi').1
  let clipped := family.image fun B => B \ S
  have hclipCard : clipped.card = family.card := Finset.card_image_of_injOn hclipInj
  have hnewDisjoint (B : Finset (Fin n)) (hB : B ∈ clipped) : Disjoint newBlock B := by
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 (hnewSub hi)
  have hnewFresh : newBlock ∉ clipped := by
    intro hB
    obtain ⟨i, hi⟩ := BlockSensitive_nonempty hnew
    exact Finset.disjoint_left.mp (hnewDisjoint newBlock hB) hi hi
  have hsensitive' (B : Finset (Fin n)) (hB : B ∈ insert newBlock clipped) :
      BlockSensitive f (combine S a y) B := by
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hnew
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      exact hclip C hC
  have hdisjoint' (A : Finset (Fin n)) (hA : A ∈ insert newBlock clipped)
      (B : Finset (Fin n)) (hB : B ∈ insert newBlock clipped) (hAB : A ≠ B) :
      A ∩ B = ∅ := by
    apply Finset.disjoint_iff_inter_eq_empty.mp
    rcases Finset.mem_insert.mp hA with hAnew | hAold
    · rcases Finset.mem_insert.mp hB with hBnew | hBold
      · exact (hAB (hAnew.trans hBnew.symm)).elim
      · rw [hAnew]
        exact hnewDisjoint B hBold
    · rcases Finset.mem_insert.mp hB with hBnew | hBold
      · rw [hBnew]
        exact (hnewDisjoint A hAold).symm
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hAold
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBold
        have hne₀ : A₀ ≠ B₀ := fun h => hAB (congrArg (fun C => C \ S) h)
        have hd : Disjoint A₀ B₀ :=
          Finset.disjoint_iff_inter_eq_empty.mpr (hdisjoint A₀ hA₀ B₀ hB₀ hne₀)
        exact hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have hcount : (insert newBlock clipped).card ≤ blockSensitivityAt f (combine S a y) := by
    unfold blockSensitivityAt
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsensitive', hdisjoint'⟩)
  rw [Finset.card_insert_of_notMem hnewFresh, hclipCard] at hcount
  change candidates.sup Finset.card < _
  rw [hcard]
  omega

/-- Assigning the coordinates of a positive maximum-degree monomial strictly decreases global
block sensitivity, for every choice of assignment. -/
theorem block_sensitivity_restrict_maxonomial_lt (f : (Fin n → Bool) → Bool)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hcoef : mobiusCoef f S ≠ 0)
    (hdegree : S.card = mobiusDegree f) (a : Fin n → Bool) :
    blockSensitivity (fun x => f (combine S a x)) < blockSensitivity f := by
  let g := fun x => f (combine S a x)
  let values := Finset.univ.image fun y : Fin n → Bool => blockSensitivityAt g y
  have hvalues : values.Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨zeroInput, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup values hvalues id
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
  change values.sup id < blockSensitivity f
  rw [hmax]
  exact (maxonomial_block_sensitivity_at_lt f hne hcoef hdegree a y).trans_le
    (blockSensitivityAt_le f (combine S a y))

/-- A positive Möbius degree is attained by a nonempty support with nonzero coefficient. -/
private theorem exists_nonempty_maxonomial (f : (Fin n → Bool) → Bool)
    (hdegree : 0 < mobiusDegree f) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ mobiusCoef f S ≠ 0 ∧ S.card = mobiusDegree f := by
  classical
  let candidates := Finset.univ.powerset.filter (fun S => mobiusCoef f S ≠ 0)
  have hp : 0 < candidates.sup Finset.card := hdegree
  obtain ⟨T, hT, -⟩ := Finset.lt_sup_iff.mp hp
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup candidates ⟨T, hT⟩ Finset.card
  change mobiusDegree f = S.card at hcard
  exact ⟨S, Finset.card_pos.mp (hcard ▸ hdegree), (Finset.mem_filter.mp hS).2, hcard.symm⟩

/-- Induction on a block-sensitivity budget constructs a tree while retaining a fixed degree
budget throughout all recursive restrictions. -/
private theorem exists_maxonomial_query_tree_aux (d : ℕ) :
    ∀ (b : ℕ) (f : (Fin n → Bool) → Bool), mobiusDegree f ≤ d → blockSensitivity f ≤ b →
      ∃ t : BoolQueryTree (Fin n) Bool,
        (∀ x, (BoolQueryTree.Run x t).1 = f x) ∧ t.MaxQueries ≤ d * b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro f hdegree hbudget
    by_cases hzero : mobiusDegree f = 0
    · refine ⟨BoolQueryTree.halt (f zeroInput), ?_, ?_⟩
      · intro x
        simpa only [BoolQueryTree.Run] using (constant_of_mobiusDegree_zero hzero x).symm
      · simp [BoolQueryTree.MaxQueries]
    obtain ⟨S, hne, hcoef, hcard⟩ := exists_nonempty_maxonomial f (Nat.pos_of_ne_zero hzero)
    have hdrop (a : Fin n → Bool) :
        blockSensitivity (fun x => f (combine S a x)) < b :=
      (block_sensitivity_restrict_maxonomial_lt f hne hcoef hcard a).trans_le hbudget
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hdrop zeroInput)
    have hbranch (a : Fin n → Bool) :
        ∃ t : BoolQueryTree (Fin n) Bool,
          (∀ x, (BoolQueryTree.Run x t).1 = f (combine S a x)) ∧
          t.MaxQueries ≤ d * (b - 1) := by
      let g := fun x => f (combine S a x)
      have hdeg : mobiusDegree g ≤ d := (maxonomial_restriction f S a).1.trans hdegree
      obtain ⟨t, ht, hcost⟩ := ih (blockSensitivity g) (hdrop a) g hdeg le_rfl
      have hrest : blockSensitivity g ≤ b - 1 := by
        have h := hdrop a
        change blockSensitivity g < b at h
        omega
      exact ⟨t, ht, hcost.trans (Nat.mul_le_mul_left d hrest)⟩
    choose next hnext hcost using hbranch
    refine ⟨queryChain S.toList zeroInput next, ?_, ?_⟩
    · intro x
      rw [queryChain_run, hnext]
      have hcombine : combine S (extendPartial x S.toList zeroInput) x = x := by
        funext i
        by_cases hi : i ∈ S
        · rw [combine_at S _ x hi]
          exact extendPartial_agrees S.toList zeroInput (Finset.mem_toList.mpr hi)
        · exact combine_out S _ x hi
      rw [hcombine]
    · calc
        _ ≤ S.card + d * (b - 1) := by
          simpa using queryChain_maxQueries S.toList zeroInput next (d * (b - 1)) hcost
        _ ≤ d + d * (b - 1) := Nat.add_le_add_right (hcard ▸ hdegree) _
        _ = d * b := by rw [add_comm, ← Nat.mul_succ, show (b - 1).succ = b by omega]

/-- Every total Boolean function has a deterministic decision tree whose depth is at most its
exact real polynomial degree times its block sensitivity. -/
theorem exists_maxonomial_query_tree (f : (Fin n → Bool) → Bool) :
    ∃ t : BoolQueryTree (Fin n) Bool,
      (∀ x, (BoolQueryTree.Run x t).1 = f x) ∧
        t.MaxQueries ≤ exactDegree f * blockSensitivity f :=
  exists_maxonomial_query_tree_aux (exactDegree f) (blockSensitivity f) f
    (mobiusDegree_le_exactDegree f) le_rfl

/-- Midrijanis's degree times block sensitivity bound on deterministic query complexity. -/
theorem deterministic_query_le_exact_degree_mul_block_sensitivity (f : (Fin n → Bool) → Bool) :
    deterministicQueryComplexity f ≤ exactDegree f * blockSensitivity f := by
  obtain ⟨t, hrun, hcost⟩ := exists_maxonomial_query_tree f
  unfold deterministicQueryComplexity
  exact (Nat.sInf_le (Set.mem_range.mpr ⟨⟨t, hrun⟩, rfl⟩)).trans hcost

end Qatlib.Concepts.QueryComplexity.DegreeMethod
