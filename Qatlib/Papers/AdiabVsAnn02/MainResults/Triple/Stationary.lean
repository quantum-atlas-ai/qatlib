/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinct reflected minimizers cannot coexist for q at least three
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- Derivative of the kinetic cost in the open interval. -/
def slope (u : ℝ) := -(4*((1-2*u)/(2*√(u*(1-u)))))

/-- Derivative of the cubic profile. -/
def grad (q : ℕ) (u : ℝ) := 4*q*(1-u)*(1-3*u)+8*u*(1-u)

/-- The middle of the spin interval is a regular point of the kinetic term. -/
theorem kinetic_derivative (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt K (slope u) u := by
  have hp := mul_pos hu.1 (sub_pos.mpr hu.2)
  have h₁ : HasDerivAt (fun v : ℝ => v*(1-v)) (1-2*u) u := by
    convert (hasDerivAt_id' u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u))
      using 1
    simp only [Pi.sub_apply]
    ring
  simpa only [K,slope,zero_sub] using!
    (hasDerivAt_const u (2:ℝ)).sub ((h₁.sqrt hp.ne').const_mul 4)

/-- First-order condition for every interior global minimum. -/
theorem stationary (hu : u ∈ Set.Ioo (0:ℝ) 1) (hb : Best q s u) :
    (1-s)*slope u+s*grad q u = 0 := by
  have h : IsLocalMin (V q s) u :=
    Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) (fun v hv => hb.2 v hv)
  exact h.hasDerivAt_eq_zero (((kinetic_derivative hu).const_mul (1-s)).add
    ((hasDerivAt_gSym q u).const_mul s))

/-- For positive interpolation parameter the center cannot minimize. -/
theorem no_middle (hq : 3 ≤ q) (hs : 0 < s) : ¬Best q s (1/2) := by
  intro hb
  have h := stationary (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1) hb
  have hz : slope (1/2) = 0 := by norm_num [slope]
  rw [hz,grad] at h
  linarith only [h,mul_neg_of_pos_of_neg hs (gSym_deriv_half_neg q hq)]

/-- The summed derivatives at reflected points have a simple cubic expression. -/
theorem reflected_stationary (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hb : Best q s u) (hc : Best q s (1-u)) :
    s*(4*q-8*(3*(q:ℝ)-2)*(u*(1-u))) = 0 := by
  have h₁ := stationary hu hb
  have h₂ := stationary (show 1-u ∈ Set.Ioo (0:ℝ) 1 from
    ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩) hc
  have hh : slope (1-u) = -slope u := by
    rw [slope,slope,sub_sub_cancel,mul_comm (1-u)]
    ring
  rw [hh] at h₂
  unfold grad at h₁ h₂
  linarith only [h₁,h₂]

/-- Strict separation from the reflection threshold. Equality would
make both reflected points stationary, in conflict with q ≥ 3. -/
theorem unequal (hq : 3 ≤ q) (hs : 0 < s) (hb : Best q s u) :
    (3*(q:ℝ)-2)*(u*(1-u)) ≠ 1 := by
  intro he
  have h₁ : 0 < u := lt_of_le_of_ne hb.1.1 (by intro h; rw [← h] at he; norm_num at he)
  have h₂ : u < 1 := lt_of_le_of_ne hb.1.2 (by intro h; rw [h] at he; norm_num at he)
  have h₃ := reflect q s u
  rw [he,sub_self,mul_zero,mul_zero] at h₃
  have hr : Best q s (1-u) :=
    ⟨⟨by linarith,by linarith⟩,fun v hv => (sub_eq_zero.mp h₃).symm.trans_le (hb.2 v hv)⟩
  have hh := (mul_eq_zero.mp (reflected_stationary ⟨h₁,h₂⟩ hb hr)).resolve_left hs.ne'
  linarith only [hh,he,show (3:ℝ) ≤ q by exact_mod_cast hq]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
