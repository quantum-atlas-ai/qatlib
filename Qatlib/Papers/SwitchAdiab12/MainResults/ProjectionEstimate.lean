/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.DifferentiatedHierarchy
public import Qatlib.Papers.SwitchAdiab12.MainResults.DiagonalBound

@[expose] public section

/-!
# The projection defect only involves earlier derivatives

In [ElgartHagedorn2012SwitchAdiab, (II.2b)] both copies of the top
operator must be removed before applying the lower-order bounds. The
remaining pairs are strictly earlier in the order 2n + k.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Majorant Finset

private theorem corners {B : Type*} [AddCommGroup B] (F : ℕ → ℕ → B)
    (n k : ℕ) (hne : 0 < n + k) :
    (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1), F i l) - F 0 0 - F n k =
    ∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
      if (i = 0 ∧ l = 0) ∨ (i = n ∧ l = k) then 0 else F i l := by
  have h₀ : (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
      if i = 0 then if l = 0 then F 0 0 else 0 else 0) = F 0 0 := by simp [sum_ite_irrel]
  have h₁ : (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
      if i = n then if l = k then F n k else 0 else 0) = F n k := by simp [sum_ite_irrel]
  conv_lhs =>
    arg 1
    arg 2
    rw [← h₀]
  conv_lhs =>
    arg 2
    rw [← h₁]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hf : i = 0 ∧ l = 0
  · rcases hf with ⟨rfl, rfl⟩
    rcases (show n ≠ 0 ∨ k ≠ 0 by omega) with hn | hk
    · simp [Ne.symm hn]
    · simp [Ne.symm hk]
  by_cases hb : i = n ∧ l = k
  · rcases hb with ⟨rfl, rfl⟩
    rcases (show i ≠ 0 ∨ l ≠ 0 by omega) with hn | hk
    · simp [hn]
    · simp [hk]
  rw [ite_eq_right (not_or.mpr ⟨hf, hb⟩)]
  split_ifs <;> first | omega | simp_all only [sub_zero]

/-- Any previously proved bounds L for combined order strictly below 2n+k
control the differentiated projection defect at order (n,k) by the interior sum. -/
theorem projection_defect (s : ℝ) (n k : ℕ) (hne : 0 < n + k)
    (L : ℕ → ℕ → ℝ)
    (ih : ∀ i l, 2 * i + l < 2 * n + k → ‖iteratedDeriv l (A.B i) s‖ ≤ L i l) :
    let X := iteratedDeriv k (A.B n) s
    ‖X - A.P s * X - X * A.P s‖ ≤ diagonal L n k := by
  let F (i l : ℕ) := k.choose l •
    (iteratedDeriv l (A.B i) s * iteratedDeriv (k - l) (A.B (n - i)) s)
  let X := iteratedDeriv k (A.B n) s
  have hf : F 0 0 = A.P s * X := by simp [F, X]
  have hb : F n k = X * A.P s := by simp [F, X]
  have hx : (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1), F i l) = X :=
    (A.differentiated_projection n k s).symm
  have h := corners F n k hne
  rw [hf, hb, hx] at h
  change ‖X - A.P s * X - X * A.P s‖ ≤ _
  rw [h]
  unfold Majorant.diagonal
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  have ht := mem_range.mp hi
  have hu := mem_range.mp hl
  split_ifs with hc
  · exact norm_zero.le
  · have ha := ih i l (by omega)
    have hb' := ih (n - i) (k - l) (by omega)
    unfold F
    rw [mul_assoc]
    exact norm_nsmul_le.trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul ha hb' (norm_nonneg _) ((norm_nonneg _).trans ha))) (Nat.cast_nonneg _))

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
