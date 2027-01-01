/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Averages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent upper tests for the actual finite cubic Hamiltonian
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking
variable {x y : Fin (n+1) → ℝ}

/-- Multiplication by the positive normalization preserves the variational bound. -/
theorem minimum (hx : Ground (symH q n s) x) (hy : ∑ i, (y i)^2 = 1) :
    E q x s ≤ E q y s :=
  mul_le_mul_of_nonneg_left (hx.2 y hy) (by unfold scale; positivity)

/-- Every coherent angle gives a simultaneous upper bound for the normalized
ground energy, with its exact finite correction factor bounded by one. -/
theorem coherent_bound (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Ground (symH q n s) x) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    E q x s ≤ V q s u := by
  have hp : 0 < n := by omega
  have h := minimum hx (normalized n (arccos (1-2*u)))
  have he : scale n = (2/(n:ℝ))^3 := by rw [scale,div_pow]; norm_num
  have hv : 0 ≤ V q s u :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (K_range u).1)
      (mul_nonneg hs.1 (gSym_nonneg _ (Nat.cast_nonneg q) _ hu.1 hu.2))
  apply h.trans
  rw [E,he,scaled_mean q hp,angle q s hu]
  exact mul_le_of_le_one_left hv (factor_bounds hn).2

/-- The actual ground energy lies below the scalar lower envelope. -/
theorem ground_le (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Ground (symH q n s) x) : E q x s ≤ bottom q s := by
  obtain ⟨u,hu,he⟩ := best_exists q s
  exact (coherent_bound hn hs hx hu.1).trans_eq he.symm

/-- The scalar lower envelope is also asymptotically sharp for the ground energy. -/
theorem ground_range (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Ground (symH q n s) x) :
    E q x s ∈ Set.Icc (bottom q s-error q n) (bottom q s) := by
  refine ⟨?_,ground_le hn hs hx⟩
  apply sub_le_iff_le_add.mpr
  have h : bottom q s = ∑ i, (x i)^2*bottom q s := by rw [← sum_mul,hx.1,one_mul]
  rw [h]
  refine le_trans ?_ (avg_bound q hn hs hx.1)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (bottom_le q s (position_bounds (by omega : 0 < n) (Nat.le_of_lt_succ i.isLt))) (sq_nonneg _)

/-- The two endpoint trials bound the energy without solving the scalar
minimization problem. -/
theorem end_tests (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : Ground (symH q n s) x) :
    E q x s ≤ s*((q:ℝ)/2+2/3) ∧ E q x s ≤ 2*(1-s) := by
  have h₀ := coherent_bound hn hs hx (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by
    constructor <;> norm_num)
  have h₁ := coherent_bound hn hs hx (Set.left_mem_Icc.mpr zero_le_one)
  rw [V,middle,gSym_half,mul_zero,zero_add] at h₀
  simp only [V,K,gSym_zero,zero_mul,sqrt_zero,mul_zero,sub_zero,add_zero] at h₁
  exact ⟨h₀,by linarith only [h₁]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
