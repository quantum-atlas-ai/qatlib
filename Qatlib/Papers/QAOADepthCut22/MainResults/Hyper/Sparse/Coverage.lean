/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Uniform
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# The site occupancy of a specified family of clauses

All positions of every tuple are sampled independently with replacement.
We can therefore count the chance of fitting into any specified set of
vertices by a product over the positions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {k R d : ℕ}

/-- Indicator that every selected tuple stays in U. -/
def mask (S : Finset E) (U : Finset V) (T : E → Fin (k+1) → V) :=
  ∏ e ∈ S, ∏ i, flag (T e i ∈ U)

omit [Fintype V] [Nonempty V] [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The multiplicative test is nonnegative. -/
theorem mask_nonneg (S : Finset E) (U : Finset V) (T : E → Fin (k+1) → V) :
    0 ≤ mask S U T :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => flag_nonneg _

omit [Fintype V] [Nonempty V] [Fintype E] [DecidableEq E] in
/-- A cover of the occupied vertices passes every coordinate test. -/
theorem mask_pass (S : Finset E) (U : Finset V) (T : E → Fin (k+1) → V)
    (h : S.biUnion (support T) ⊆ U) : mask S U T = 1 := by
  refine Finset.prod_eq_one fun e he => Finset.prod_eq_one fun i _ => flag_one ?_
  exact h (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

omit [Nonempty V] in
/-- Uniform membership in one finite set. -/
theorem entry (U : Finset V) :
    (𝔼 v, flag (v ∈ U)) = (U.card : ℝ) / Fintype.card V := by
  rw [Fintype.expect_eq_sum_div_card]
  have he (v : V) : flag (v ∈ U) = if v ∈ U then (1:ℝ) else 0 := by
    split
    · exact flag_one ‹_›
    · exact flag_zero ‹_›
  simp only [he,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- Exact probability that all the indicated positions lie in U. -/
theorem mask_mean (S : Finset E) (U : Finset V) (k : ℕ) :
    (𝔼 T : E → Fin (k+1) → V, mask S U T) =
      ((U.card : ℝ) / Fintype.card V) ^ ((k+1)*S.card) := by
  have h : (𝔼 z : Fin (k+1) → V, ∏ i, flag (z i ∈ U)) =
      ((U.card : ℝ) / Fintype.card V) ^ (k+1) := by
    rw [product (fun (_ : Fin (k+1)) v => flag (v ∈ U))]
    simp only [entry,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold mask
  rw [subproduct S (fun _ (z : Fin (k+1) → V) => ∏ i, flag (z i ∈ U))]
  simp only [h,Finset.prod_const,pow_mul]

omit [Nonempty V] [Fintype E] [DecidableEq E] in
/-- Any family using at most s·k vertices is covered by an s·k-element
set when the universe is large enough. -/
theorem cover (S : Finset E) (T : E → Fin (k+1) → V) {u : ℕ}
    (hn : u ≤ Fintype.card V) :
    flag ((S.biUnion (support T)).card ≤ u) ≤
      ∑ U ∈ Finset.univ.powersetCard u, mask S U T := by
  by_cases h : (S.biUnion (support T)).card ≤ u
  · obtain ⟨U,hU,hsub,heq⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _)
      h (by simpa using hn)
    rw [flag_one h,← mask_pass S U T hU]
    exact Finset.single_le_sum (f := fun U => mask S U T) (fun _ _ => mask_nonneg _ _ _)
      (Finset.mem_powersetCard.mpr ⟨hsub,heq⟩)
  · rw [flag_zero h]
    exact Finset.sum_nonneg fun _ _ => mask_nonneg _ _ _

/-- A union bound over the possible vertex sets of a specified size. -/
theorem few_sites (S : Finset E) (k : ℕ) {u : ℕ} (hn : u ≤ Fintype.card V) :
    chance (fun T : E → Fin (k+1) → V => (S.biUnion (support T)).card ≤ u) ≤
      (Fintype.card V : ℝ)^u * ((u:ℝ) / Fintype.card V) ^ ((k+1)*S.card) := by
  refine (Finset.expect_le_expect (s := Finset.univ) fun T _ => cover S T hn).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (((u:ℝ) / Fintype.card V)^((k+1)*S.card))
    (fun U hu => (mask_mean S U k).trans_le ?_)).trans ?_
  · rw [(Finset.mem_powersetCard.mp hu).2]
  · rw [nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_pow _ _

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
