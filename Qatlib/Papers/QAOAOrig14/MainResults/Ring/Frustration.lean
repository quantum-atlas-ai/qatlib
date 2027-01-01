/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Optimum
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# One unavoidable loss on the modified even ring

The ordinary edges would force alternation up to the closing
position. That last edge would then require agreement of opposite
bits. Thus every measurement loses at least one clause.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {n : ℕ} (x : Fin (n+3) → Bool)

/-- The distinguished edge requires equal bits. Every other edge
requires unequal bits. At least one of those tests fails. -/
theorem missed (hn : Even (n+3)) :
    ∃ i, reward (Fin.last (n+2)) i x = 0 := by
  by_contra! h
  have changes (i : Fin (n+3)) : x i = x (i+1) ↔ i = Fin.last (n+2) := by
    have hi := h i
    rw [reward_eq] at hi
    exact of_not_not fun hne => hi (ite_eq_right hne)
  have alt (i : Fin (n+3)) : x i = if i.val % 2 = 0 then x 0 else !(x 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have he : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i),Fin.val_castSucc,Fin.val_succ]
      have hh := mt (changes i.castSucc).mp (Fin.castSucc_lt_last i).ne
      rw [he,ih,Fin.val_castSucc] at hh
      rw [Fin.val_succ]
      by_cases h0 : i.val % 2 = 0
      · rw [ite_eq_left h0] at hh
        rw [ite_eq_right (by omega : (i.val+1) % 2 ≠ 0)]
        cases ha : x 0 <;> cases hb : x i.succ <;> simp_all
      · rw [ite_eq_right h0] at hh
        rw [ite_eq_left (by omega : (i.val+1) % 2 = 0)]
        cases ha : x 0 <;> cases hb : x i.succ <;> simp_all
  have hc := (changes (Fin.last (n+2))).mpr rfl
  have he : Fin.last (n+2) + 1 = 0 := Fin.ext (by rw [Fin.val_add_one]; simp)
  have hodd : (n+2) % 2 ≠ 0 := by rw [Nat.even_iff] at hn; omega
  rw [he,alt (Fin.last (n+2)),Fin.val_last,ite_eq_right hodd] at hc
  cases hh : x 0 <;> simp [hh] at hc

/-- The modified cost has a deterministic ceiling of N−1. -/
theorem cost_upper (hn : Even (n+3)) : cost (Fin.last (n+2)) x ≤ ((n+2:ℕ):ℝ) := by
  obtain ⟨i,hi⟩ := missed x hn
  rw [cost,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,zero_add]
  have ht (j : Fin (n+3)) : reward (Fin.last (n+2)) j x ≤ 1 := by
    rw [reward_eq]
    split <;> norm_num
  refine (Finset.sum_le_sum fun j _ => ht j).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]
  norm_num

/-- The bound holds for every choice of angles under the Born law. -/
theorem observe_upper (hn : Even (n+3)) {p : ℕ} (β γ : Fin p → ℝ) :
    let C := cost (Fin.last (n+2))
    observe C β γ C ≤ ((n+2:ℕ):ℝ) := by
  intro C
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (cost_upper z hn) (Circuit.probability_nonneg β γ C z)
  rw [← Finset.sum_mul,Circuit.probability_total,one_mul] at h
  exact h

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
