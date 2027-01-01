/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Infinite radius from the two-step scalar recurrence
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


variable {a b K : ℝ}

/-- The shifted contribution at a fixed radius is bounded
by the same coefficient bound times the fixed power R^(2d). -/
theorem shift_bound (hR : 1 ≤ R) (hK : 0 ≤ K)
    (h : ∀ j, j < n+2 → terms d a b j*R^j ≤ K) :
    shifted d (terms d a b) n * R^n ≤ K*R^(2*d) := by
  have hr := zero_le_one.trans hR
  unfold shifted
  split
  · rename_i hn
    calc
      _ = terms d a b (n-2*d)*R^(n-2*d)*R^(2*d) := by
        rw [mul_assoc,← pow_add,Nat.sub_add_cancel hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h _ (by omega)) (by positivity)
  rw [zero_mul]
  positivity

/-- Beyond a radius-dependent cutoff the recurrence preserves
a uniform term bound. -/
theorem continue_bound (hR : 1 ≤ R) (hK : 0 ≤ K)
    (h : ∀ j, j < n+2 → terms d a b j*R^j ≤ K)
    (hn : (1+R^(2*d))*R^2 ≤ n+1) :
    terms d a b (n+2)*R^(n+2) ≤ K := by
  have h₁ := h n (by omega)
  have h₂ := shift_bound hR hK h
  rw [step,div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_add,← mul_assoc,add_mul]
  calc
    _ ≤ (K+K*R^(2*d))*R^2 := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (by positivity)
    _ = K*((1+R^(2*d))*R^2) := by ring
    _ ≤ K*((n:ℝ)+1) := mul_le_mul_of_nonneg_left hn hK
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Each fundamental coefficient sequence has infinite radius
of convergence. The bound is allowed to depend on the radius. -/
theorem entire (d : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Coefficients (terms d a b) := by
  refine ⟨terms_nonnegative d ha hb,fun R hR => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+R^(2*d))*R^2)
  have hr := zero_le_one.trans hR
  let K := ∑ i ∈ Finset.range (N+2), terms d a b i * R^i
  have hi (i : ℕ) : 0 ≤ terms d a b i * R^i :=
    mul_nonneg (terms_nonnegative _ ha hb _) (by positivity)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hi i
  refine ⟨K,hK,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N+2
    · exact Finset.single_le_sum (fun i _ => hi i) (Finset.mem_range.mpr hn)
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have hm : (N:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show N ≤ m by omega)
    exact continue_bound hR hK ih (by linarith)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
