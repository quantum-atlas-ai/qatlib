/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Pairing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance of the total number of coordinate coincidences
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [Nonempty V] [DecidableEq V]

/-- Centered number of ordered off-diagonal coincidences. -/
def fluctuation (x : I → V) := ∑ z, contrast x z

/-- Each row of the second moment involves at most two orderings
of a single unordered pair. -/
theorem two_orders (z : I × I) :
    (∑ w, 𝔼 x : I → V, contrast x z * contrast x w) ≤ 2 * (1 / (Fintype.card V : ℝ)) := by
  let g (w : I × I) := 𝔼 x : I → V, contrast x z * contrast x w
  let S : Finset (I × I) := {z,z.swap}
  have heq : ∑ w ∈ S, g w = ∑ w, g w := by
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    exact unrelated z w (fun h => hw (by simp [S,h])) (fun h => hw (by simp [S,h]))
  change (∑ w, g w) ≤ _
  rw [← heq]
  have h := Finset.sum_le_card_nsmul S g (1 / (Fintype.card V : ℝ))
    (fun w hw => matching z w (by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hw))
  rw [nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hs : S.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  exact_mod_cast hs

/-- The expectation is over all assignments of slots to sites. -/
theorem fluctuation_second (I V : Type) [Fintype I] [DecidableEq I]
    [Fintype V] [Nonempty V] [DecidableEq V] :
    (𝔼 x : I → V, fluctuation x ^ 2) ≤ 2 * (Fintype.card I : ℝ)^2 / Fintype.card V := by
  simp only [fluctuation,sq,Finset.sum_mul_sum,Finset.expect_sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun z _ => two_orders (V := V) z)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  ring

/-- A deviation as large as the number of independent slots has
probability at most 2/n. -/
theorem fluctuation_tail (I V : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype V] [Nonempty V] [DecidableEq V] :
    chance (fun x : I → V => (Fintype.card I : ℝ) < fluctuation x) ≤
      2 / (Fintype.card V : ℝ) := by
  have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  refine (markov _ _ (fun x => sq_nonneg (fluctuation x))
    (fun _ h => pow_le_pow_left₀ hn.le h.le 2)).trans ?_
  exact (fluctuation_second I V).trans_eq (by ring)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
