/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.AllMinimum
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Tracking
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearGuarantee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform energy bounds on the complete bit basis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- Uniform physical cost range for each input string. -/
theorem price_range (hq : 3 ≤ q) (hn : 4 ≤ n) (z : Bits n) :
    cost13 q n (hammingWeight z) ∈ Set.Icc (0:ℝ) (sizeBound q n) := by
  have h := weight_le z
  refine ⟨(show 0 ≤ (n:ℝ)^2*hammingWeight z/24 by positivity).trans (cubic_lower hn hq h),?_⟩
  have hu : (hammingWeight z:ℝ) ≤ n := by exact_mod_cast h
  apply (cubic_upper q h).trans
  unfold sizeBound
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

/-- Only the all-zero string has zero energy. -/
theorem price_zero (hq : 3 ≤ q) (hn : 4 ≤ n) (z : Bits n) :
    cost13 q n (hammingWeight z) = 0 ↔ z = (fun _ => false) := by
  rw [← weight_zero]
  constructor
  · intro h
    by_contra hh
    have h₁ := Nat.pos_of_ne_zero hh
    have h₂ := (show 0 < (n:ℝ)^2*hammingWeight z/24 by positivity).trans_le
      (cubic_lower hn hq (weight_le z))
    exact h₂.ne' h
  intro h
  rw [h,cost13_zero]

/-- Bound the driver by incidence counting in the original units. -/
theorem field_cap (q : ℕ) (hn : 4 ≤ n) :
    (Nat.choose (n-1) 2:ℝ)*n ≤ sizeBound q n := by
  have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
  have he : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith only [hh,sq_nonneg (n:ℝ)]
  apply (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)).trans
  unfold sizeBound
  rw [← pow_succ]
  exact le_mul_of_one_le_left (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) q])

/-- Using a largest coordinate of an eigenvector controls the whole
spectral interval. This includes every nonsymmetric mode. -/
theorem eigen_box (hq : 3 ≤ q) (hn : 4 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    {x : Bits n → ℝ} (hx : x ≠ 0) (he : matrix q n s *ᵥ x = u • x) :
    u ∈ Set.Icc (0:ℝ) (sizeBound q n) := by
  obtain ⟨z,hz,hm⟩ := Detuning.maximum (x := fun _ => (1:ℝ)) (fun _ => zero_lt_one) hx
  simp only [mul_one] at hm
  have h₁ : |∑ i, x (Annealing.flip i z)| ≤ n*|x z| :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hm (Annealing.flip i z)).trans_eq
      (by simp))
  have h₂ := div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2)
    (Nat.cast_nonneg (α := ℝ) (Nat.choose (n-1) 2))) (show (0:ℝ) ≤ 2 by norm_num)
  have h₃ := congrArg abs (cube_rows he z)
  unfold field at h₃
  rw [abs_mul,abs_mul,abs_of_nonneg h₂] at h₃
  have hh := h₃.trans_le (mul_le_mul_of_nonneg_left h₁ h₂)
  rw [← mul_assoc _ (n:ℝ)] at hh
  have hv := abs_le.mp (le_of_mul_le_mul_right hh hz)
  unfold Tunneling.onsite at hv
  obtain ⟨ha,hb⟩ := price_range hq hn z
  constructor
  · linarith only [hv.2,mul_nonneg hs.1 ha]
  linarith only [hv.1,mul_le_mul_of_nonneg_left hb hs.1,
    mul_le_mul_of_nonneg_left (field_cap q hn) (sub_nonneg.mpr hs.2)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
