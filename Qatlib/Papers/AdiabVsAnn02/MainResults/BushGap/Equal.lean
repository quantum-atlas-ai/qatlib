/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Tracking
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The equal per-bit choice singled out after Eq. (49)

This example is attributed to reference [1] on p. 15. The independent
proof here tests the stated parameter dependence using the same physical
driver and the all-time accuracy criterion of Section 2.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Filter
open scoped Topology

/-- For equal physical fields, tracking to some fixed positive
accuracy requires exponential physical time. -/
theorem equal_time :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 1 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ T : ℝ, 0 < T → Tracks n (1/((n:ℝ)+1)) T ε → B^n ≤ T := by
  obtain ⟨ε,hε,B,hB,h⟩ := state_time (D := 1/2) (by constructor <;> norm_num)
  refine ⟨ε,hε,B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hh hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact hh _ ⟨by positivity,(one_div_le_one_div (by positivity) (by norm_num)).mpr
    (by linarith)⟩

/-- No polynomial duration bound can support this fixed tracking
accuracy, uniformly in all root multipliers below a fixed cap. -/
theorem polynomial_impossible {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ d ∈ Set.Ioc (0:ℝ) D, ∀ T : ℝ, 0 < T → T ≤ A*(n:ℝ)^k → ¬Tracks n d T ε := by
  obtain ⟨ε,hε,B,hB,h⟩ := state_time hD
  refine ⟨ε,hε,?_⟩
  intro A k
  have hp := zero_lt_one.trans hB
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hB)).const_mul A
  rw [mul_zero] at hh
  filter_upwards [h,hh.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  intro d hd T hT ht hc
  change A*((n:ℝ)^k*B⁻¹^n) < 1 at hs
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (pow_pos hp n),one_mul] at hs
  exact (not_le_of_gt hs) ((hn d hd T hT hc).trans ht)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
