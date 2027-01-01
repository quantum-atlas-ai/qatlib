/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The total quadratic occupancy deviation

The second factorial moment of the occupancy counts the off-diagonal
coincidences. Its expectation is of order the number of slots. The
centered contribution is controlled by the previous variance estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

/-- Number of occupied slots at site v, including all multiplicities. -/
def visits (x : I → V) (v : V) := (Finset.univ.filter fun i => x i = v).card

omit [Fintype V] in
/-- Cardinality as a real sum of indicators. -/
theorem visits_eq (x : I → V) (v : V) :
    (visits x v : ℝ) = ∑ i, flag (x i = v) := by
  have h (i : I) : flag (x i = v) = if x i = v then (1:ℝ) else 0 := by
    split
    · exact flag_one ‹_›
    · exact flag_zero ‹_›
  simp only [h,Finset.sum_boole,visits]

/-- Counting all slots by their value. -/
theorem visits_total (x : I → V) : ∑ v, (visits x v : ℝ) = Fintype.card I := by
  simp only [visits_eq]
  rw [Finset.sum_comm]
  have he (i) : ∑ v, flag (x i = v) = 1 := by
    rw [Finset.sum_eq_single (x i)]
    · exact flag_one rfl
    · exact fun _ _ h => flag_zero (Ne.symm h)
    · simp
  simp [he]

/-- Counting all equal pairs of slots, including diagonal pairs. -/
theorem visits_sq (x : I → V) : ∑ v, (visits x v : ℝ)^2 =
    ∑ z : I × I, flag (x z.1 = x z.2) := by
  have he (z : I × I) :
      ∑ v, flag (x z.1 = v) * flag (x z.2 = v) = flag (x z.1 = x z.2) := by
    rw [Finset.sum_eq_single (x z.2)]
    · rw [flag_one (rfl : x z.2 = x z.2),mul_one]
    · intro v _ hv
      rw [flag_zero (Ne.symm hv),mul_zero]
    · simp
  simp only [visits_eq,sq,Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => he (i,j))

variable [DecidableEq I]

omit [DecidableEq V] in
/-- Including self-pairs costs at most the number of slots. -/
theorem coincidence_bound (x : I → V) :
    (∑ z : I × I, flag (x z.1 = x z.2)) ≤
      fluctuation x + (Fintype.card I : ℝ)^2 / Fintype.card V + Fintype.card I := by
  have h (z : I × I) :
      flag (x z.1 = x z.2) ≤ contrast x z + 1 / (Fintype.card V : ℝ) +
        (if z.1 = z.2 then 1 else 0) := by
    by_cases hz : z.1 = z.2
    · simp [contrast,hz,flag]
    · rw [contrast,ite_eq_right hz,pair,ite_eq_right hz,sub_add_cancel,add_zero]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ => h z
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul] at ht
  have hd : (∑ z : I × I, if z.1 = z.2 then (1:ℝ) else 0) = Fintype.card I := by
    rw [Fintype.sum_prod_type]
    simp
  rw [hd,mul_one_div,← sq] at ht
  exact ht

/-- Total squared deviation of all site incidences from their mean. -/
theorem centered_visits [Nonempty V] (x : I → V) {d : ℝ}
    (hm : (Fintype.card I : ℝ) = d * Fintype.card V)
    (hf : fluctuation x ≤ Fintype.card I) :
    ∑ v, ((visits x v : ℝ)-d)^2 ≤ 2 * d * Fintype.card V := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : (Fintype.card I : ℝ)^2 / Fintype.card V = d^2 * Fintype.card V := by
    rw [hm]
    field_simp
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    visits_sq,visits_total]
  have hh := coincidence_bound x
  rw [hs] at hh
  rw [hm] at hh hf ⊢
  linarith only [hh,hf]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
