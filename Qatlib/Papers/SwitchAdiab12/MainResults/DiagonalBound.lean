/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.CoefficientBound

@[expose] public section

/-!
# The interior sum in the differentiated projection equation

In the double sum from [ElgartHagedorn2012SwitchAdiab, (II.2b)],
the corners are both copies of the unknown highest-order operator
multiplied by the projection on one side. Both are removed exactly.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Majorant

open Finset Weights

/-- Interior part of the differentiated idempotence relation. The two removed
indices are the left and right products with the zeroth projection. -/
def diagonal (L : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
    if (i = 0 ∧ l = 0) ∨ (i = n ∧ l = k) then 0
    else (k.choose l : ℝ) * L i l * L (n - i) (k - l)

private def kernel (n k i l : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ min (l + 3 * i) (k - l + 3 * (n - i))

private theorem total_kernel (n k : ℕ) :
    (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1), kernel n k i l) ≤ 11 / 4 := by
  let q : ℝ := (1 / 4) ^ 3
  calc
    _ ≤ ∑ i ∈ range (n + 1), (q ^ i + q ^ (n - i)) / (1 - 1 / 4) := by
      refine sum_le_sum fun i _ => ?_
      unfold q kernel
      rw [← pow_mul, ← pow_mul]
      exact min_sum _ (by norm_num) (by norm_num) k (3 * i) (3 * (n - i))
    _ = ((∑ i ∈ range (n + 1), q ^ i) + (∑ i ∈ range (n + 1), q ^ i)) / (1 - 1 / 4) := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      have h : (∑ i ∈ range (n + 1), q ^ (n - i)) = ∑ i ∈ range (n + 1), q ^ i := by
        simpa using sum_range_reflect (fun i => q ^ i) (n + 1)
      rw [h]
    _ ≤ _ := by
      have ht := geometric q (by norm_num [q]) (by norm_num [q]) (n + 1)
      refine le_trans (div_le_div_of_nonneg_right (add_le_add ht ht) (by norm_num)) ?_
      norm_num [q]

private theorem corner (i l : ℕ) (v : ℝ) :
    (∑ a ∈ range (i + 1), ∑ b ∈ range (l + 1),
      if a = i then if b = l then v else 0 else 0) = v := by
  simp [sum_ite_irrel]

private theorem interior_term {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g)
    {i l n k : ℕ} (hi : i ≤ n) (hl : l ≤ k) (hf : ¬ (i = 0 ∧ l = 0))
    (hb : ¬ (i = n ∧ l = k)) :
    (k.choose l : ℝ) * bound α ρ g i l * bound α ρ g (n - i) (k - l) ≤
      kernel n k i l * (bound α ρ g n k / 2) := by
  have h := shifted_interior (2 * α) (by linarith) k l (3 * i) (3 * (n - i)) hl
    (by omega) (by omega)
  rw [show 3 * i + 3 * (n - i) = 3 * n by omega] at h
  have hs := mul_le_mul_of_nonneg_left h (mul_nonneg (scale_pos hρ hg i l).le
    (scale_pos hρ hg (n - i) (k - l)).le)
  unfold bound kernel
  conv_rhs at hs =>
    rw [scale_mul, Nat.add_sub_of_le hi, Nat.add_sub_of_le hl]
  convert hs using 1 <;> ring

/-- The diagonal contribution costs at most 3/8 of the majorant at every
nonconstant order. Both end terms are subtracted before estimating the interior. -/
theorem diagonal_le {α ρ g : ℝ} (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g)
    (n k : ℕ) (hne : 0 < n + k) :
    diagonal (bound α ρ g) n k ≤ 3 / 8 * bound α ρ g n k := by
  let L := bound α ρ g n k
  have hf : (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
      if i = 0 then if l = 0 then L / 2 else 0 else 0) = L / 2 := by
    simp [sum_ite_irrel]
  have hb := corner n k (L / 2)
  have h : diagonal (bound α ρ g) n k + L / 2 + L / 2 ≤ (11 / 4) * (L / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_kernel n k)
      (div_nonneg (bound_pos α hρ hg _ _).le (by norm_num)))
    unfold diagonal
    conv_lhs =>
      arg 1
      arg 2
      rw [← hf]
    conv_lhs =>
      arg 2
      rw [← hb]
    rw [← sum_add_distrib, ← sum_add_distrib, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, sum_mul]
    refine sum_le_sum fun l hl => ?_
    by_cases h₀ : i = 0 ∧ l = 0
    · rcases h₀ with ⟨rfl, rfl⟩
      rcases (show n ≠ 0 ∨ k ≠ 0 by omega) with hn | hk
      · simp [kernel, Ne.symm hn]
      · simp [kernel, Ne.symm hk]
    by_cases h₁ : i = n ∧ l = k
    · rcases h₁ with ⟨rfl, rfl⟩
      rcases (show i ≠ 0 ∨ l ≠ 0 by omega) with hn | hk
      · simp [kernel, hn]
      · simp [kernel, hk]
    have h₀' : (if i = 0 then if l = 0 then L / 2 else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    have h₁' : (if i = n then if l = k then L / 2 else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [ite_eq_right (not_or.mpr ⟨h₀, h₁⟩), h₀', h₁', add_zero, add_zero]
    exact interior_term hα hρ hg (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hl)) h₀ h₁
  change _ ≤ 3 / 8 * L
  linarith

end Qatlib.Papers.SwitchAdiab12.MainResults.Majorant
