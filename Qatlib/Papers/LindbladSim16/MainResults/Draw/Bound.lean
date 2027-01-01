/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Law
public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Weight

@[expose] public section

/-!
# One Bernoulli gate suffices for the desired proposal scale
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Mass (normalization freeMass)

variable {F : ℕ → ℝ} {N x y : ℝ}

/-- In a short segment the unnormalized count prior has mass at most
twice the uniform upper bound on its residual factors. -/
theorem total_bound (hs : 0 ≤ x) (hx : x ≤ Real.log 2) (hN : 0 ≤ N)
    (hf : ∀ k, F k ≤ N) (h : ℕ) :
    total h (prior x F) ≤ 2*N := by
  rw [total,Fin.sum_univ_eq_sum_range (prior x F)]
  calc
    _ ≤ N * ∑ i ∈ Finset.range (h+1), x^i / i.factorial := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [prior,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hf i) (by positivity))
        (by positivity)
    _ ≤ N * 2 := by
      refine mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg hs _).trans ?_) hN
      exact (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by norm_num))
    _ = _ := mul_comm _ _

theorem budget (hs : 0 ≤ x) (hx : x ≤ Real.log 2)
    (hf : ∀ k, 0 ≤ F k) (h₀ : 0 < F 0) (hn : ∀ k, F k ≤ N) (h : ℕ) :
    Budget h (prior x F) N := by
  have he : ∀ k, 0 ≤ prior x F k := fun k =>
    div_nonneg (mul_nonneg (hf k) (pow_nonneg hs _)) (Nat.cast_nonneg _)
  have hN := (h₀.trans_le (hn 0)).le
  refine ⟨he,?_,(total_bound hs hx hN hn h).trans (by linarith only [hN])⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun k : Fin (h+1) => prior x F k)
    (fun k _ => he k) (Finset.mem_univ 0))
  simpa [prior] using h₀

theorem free_ge (hx : 0 ≤ x) (r h : ℕ) : 1 ≤ freeMass x r h := by
  unfold freeMass
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos h)))
  simp

theorem free_le (hx : 0 ≤ x) {b s : ℕ} (hb : b ≤ r) (hs : s ≤ h) :
    freeMass x b s ≤ freeMass x r h := by
  unfold freeMass
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hs)) (fun i _ _ => by positivity))
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose i hb)) (by positivity)

theorem normalization_ge (hy : 0 ≤ y) (x : ℝ) (r h : ℕ) :
    freeMass x r h ^ 2 ≤ normalization x y r h := by
  unfold normalization
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos h)))
  simp

end Qatlib.Papers.LindbladSim16.MainResults.Draw
