/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Slices
import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Coupled instances on a deterministic interpolation grid

L equal blocks are replaced one at a time. Every pair with the anchor
has the fixed-count law at that grid point. Successive pairs need not
be independent.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators

/-- Clause labels on a grid with L blocks of m clauses each. -/
abbrev Edge (L m : ℕ) := Fin (L*m)

/-- A single sample containing both complete signed lists. -/
abbrev Draw (V : Type) (k L m : ℕ) := Joint V (Edge L m) k

variable {V : Type} {k L m i : ℕ}

/-- Common prefix at step i, leaving i private blocks. -/
def common (L m i : ℕ) (e : Edge L m) := e.val < (L-i)*m

instance (L m i : ℕ) (e : Edge L m) : Decidable (common L m i e) := by
  unfold common
  infer_instance

/-- Fixed-count signed instance at a specified grid point. -/
def point (z : Draw V k L m) (i : ℕ) := mix (common L m i) z

/-- The first left list is used verbatim at the anchor. -/
theorem anchor (z : Draw V k L m) : point z 0 = z.1 := by
  funext e
  exact ite_eq_left (show common L m 0 e from e.isLt)

/-- The final list is the independent second sample. -/
theorem independent (z : Draw V k L m) : point z L = z.2 := by
  funext e
  exact ite_eq_right (by simp [common] : ¬common L m L e)

/-- Exact length of the shared prefix. -/
theorem common_count (L m i : ℕ) :
    Fintype.card (Subtype (common L m i)) = (L-i)*m := by
  rw [Fintype.card_subtype]
  unfold common
  rw [Fin.card_filter_val_lt,min_eq_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))]

/-- Exact length of each private part. -/
theorem private_count (m : ℕ) (hi : i ≤ L) :
    Fintype.card {e // ¬common L m i e} = i*m := by
  rw [Fintype.card_subtype_compl,common_count,Fintype.card_fin,Nat.sub_mul]
  have := Nat.mul_le_mul_right m hi
  omega

/-- Successive original graphs differ at most on one block of m labels. -/
theorem point_step (z : Draw V k L m) (hi : i < L) :
    ∃ C : Finset (Edge L m), changes (rows (point z i)) (rows (point z (i+1)))
      (marks (point z i)) (marks (point z (i+1))) C ∧ C.card = m := by
  let S j := Finset.univ.filter (common L m j)
  have h (j) : (S j).card = (L-j)*m := by
    rw [← common_count,Fintype.card_subtype]
  have hs : S (i+1) ⊆ S i := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le
      (Finset.mem_filter.mp he).2 (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) L))⟩
  refine ⟨S i \ S (i+1),?_,?_⟩
  · intro e he
    have heq : common L m i e ↔ common L m (i+1) e := by
      constructor
      · intro h'
        by_contra hn
        exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩,
          fun h'' => hn (Finset.mem_filter.mp h'').2⟩)
      · intro h'
        exact (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))).2
    have he' : point z i e = point z (i+1) e := by
      by_cases hh : common L m i e
      · simp [point,mix,hh,heq.mp hh]
      · simp [point,mix,hh,mt heq.mpr hh]
    exact ⟨congrArg Prod.fst he',congrArg Prod.snd he'⟩
  · rw [Finset.card_sdiff_of_subset hs,h,h,show L-i = L-(i+1)+1 by omega,Nat.succ_mul]
    omega

/-- Each grid marginal with the anchor realizes the corresponding
conditional coupled law. -/
theorem point_slice [Fintype V] [Nonempty V] (k m : ℕ) (hi : i ≤ L) (B : Test V) :
    chance (fun z : Draw V k L m => B (evaluate (point z 0)) (evaluate (point z i))) =
      slice k B ((L-i)*m) (i*m) (i*m) := by
  simp_rw [anchor]
  rw [← common_count,← private_count m hi]
  exact masked_slice _ _ _

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
