/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential width for the variation of the bush ground state

First choose a positive margin below the threshold and then choose
the strip width. The cut contribution is exponentially smaller than
the parameter window used for the two nearby energy comparisons.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Real Filter
open scoped Topology

/-- Choose a stronger field margin while leaving room for a separate
estimate of the ordinary-bit couplings in the same strip. -/
theorem ample_margin {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε ∈ Set.Ioc (0:ℝ) (1/128), ∀ᶠ n : ℕ in atTop, ∀ d ≤ D,
      strength n d ≤ (1-128*ε)*n := by
  obtain ⟨η,hη,hm⟩ := eventual_margin hD
  refine ⟨η/32,⟨by linarith [hη.1],by linarith [hη.2]⟩,?_⟩
  rw [show 128*(η/32) = 4*η by ring]
  exact hm

/-- A single exponentially short window works at every large size.
The integer width m is chosen before locating the balanced parameter. -/
theorem scales {ε : ℝ} (hε : ε ∈ Set.Ioc (0:ℝ) (1/128)) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      1 ≤ ε*n ∧ n*r^n ≤ 1/4 ∧ ∃ m : ℕ, 1 ≤ m ∧ 8*m ≤ n ∧
        5*(m:ℝ) ≤ n*ε^2 ∧ 4*(n:ℝ)*(1-2*ε)^(2*m) ≤ r^n/64 := by
  obtain ⟨b,hb,hm⟩ := strip_fraction hε.1
  have hp : 0 < b := by omega
  let r := exp (-ε/b)
  have hr : 0 < r := exp_pos _
  have hu : r < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hε.1) (by positivity))
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hu
  simp only [pow_one] at hh
  refine ⟨r,⟨hr,hu⟩,?_⟩
  filter_upwards [eventually_ge_atTop b,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε)),hh.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/256))] with n hn he h
  change (n:ℝ)*r^n < 1/256 at h
  obtain ⟨hm₀,h₁,h₂,h₃⟩ := hm n hn
  refine ⟨by linarith [(div_le_iff₀ hε.1).mp he],by linarith,n/b,hm₀,h₁,h₂,?_⟩
  have hv : 0 ≤ 1-2*ε := by linarith [hε.2]
  have h₀ : (1-2*ε)^(n/b) ≤ r^n := by
    have h₄ : 1-2*ε ≤ exp (-2*ε) := by linarith [add_one_le_exp (-2*ε)]
    refine (pow_le_pow_left₀ hv h₄ _).trans ?_
    rw [← exp_nat_mul,show r = exp (-ε/b) from rfl,← exp_nat_mul,exp_le_exp,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h₅ : (n:ℝ) ≤ 2*(b:ℝ)*((n/b:ℕ):ℝ) := by exact_mod_cast h₃
    linarith only [mul_le_mul_of_nonneg_left h₅ hε.1.le]
  rw [two_mul (n/b),pow_add]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h₀ h₀ (pow_nonneg hv _) (pow_nonneg hr.le _)) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.le (pow_nonneg hr.le n)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
