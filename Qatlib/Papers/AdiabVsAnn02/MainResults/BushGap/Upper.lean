/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Cut
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform exponential upper bound below the field threshold

The multiplier may vary with n, provided it is positive and eventually
bounded above by a fixed number strictly smaller than one. In particular
the unit-strength field on every bit has multiplier 1/(n+1).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Filter Real
open scoped Topology

private theorem geometric {ε : ℝ} (hε : ε ∈ Set.Ioc (0:ℝ) (1/4))
    {b : ℕ} (hb : 0 < b) {m : ℕ} (hn : n ≤ 2*b*m) :
    (1-2*ε)^(2*m) ≤ exp (-ε/b) ^ n * exp (-ε/b) ^ n := by
  have hp : 0 ≤ 1-2*ε := by linarith [hε.2]
  have he : 1-2*ε ≤ exp (-2*ε) := by linarith [add_one_le_exp (-2*ε)]
  refine (pow_le_pow_left₀ hp he _).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,← two_mul,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh : (n:ℝ) ≤ 2*(b:ℝ)*m := by exact_mod_cast hn
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh hε.1.le]

/-- An explicit margin below n for the total root field suffices
to get a common geometric upper bound for the minimum gap. -/
theorem margin_upper {ε : ℝ} (hε : ε ∈ Set.Ioc (0:ℝ) (1/4)) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d →
      strength n d ≤ (1-4*ε)*n → bushLamGap n d ≤ r^n := by
  obtain ⟨b,hb,h⟩ := strip_fraction hε.1
  have hp : 0 < b := by omega
  let r := exp (-ε/b)
  have hr : 0 < r := exp_pos _
  have hu : r < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hε.1) (by positivity))
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hu).const_mul 4
  simp only [mul_zero,pow_one] at hh
  refine ⟨r,⟨hr,hu⟩,?_⟩
  filter_upwards [eventually_ge_atTop b,hh.eventually (gt_mem_nhds zero_lt_one)] with n hn hl
  intro d hd hf
  obtain ⟨hm,hx,hw,hk⟩ := h n hn
  have hm' := geometric hε hp hk
  change 4*((n:ℝ)*r^n) < 1 at hl
  refine (upper hd hm hx hε hw hf).trans ?_
  refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 4*(n:ℝ))).trans ?_
  change 4*(n:ℝ)*(r^n*r^n) ≤ r^n
  rw [← mul_assoc, mul_assoc (4:ℝ) n]
  exact mul_le_of_le_one_left (pow_nonneg hr.le _) hl.le

/-- Converting a bound on the multiplier into a margin on the
physical coefficient includes the extra one in λ(n+1). -/
theorem eventual_margin {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε ∈ Set.Ioc (0:ℝ) (1/4), ∀ᶠ n : ℕ in atTop, ∀ d ≤ D,
      strength n d ≤ (1-4*ε)*n := by
  refine ⟨(1-D)/8,⟨by linarith [hD.2],by linarith [hD.1]⟩,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*D/(1-D)))] with n hn
  intro d hd
  have hh := (div_le_iff₀ (sub_pos.mpr hD.2)).mp hn
  unfold strength
  linarith only [hh,mul_le_mul_of_nonneg_right hd (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- Uniform exponential smallness for every positive multiplier at
most D. The common base can depend on D strictly below one. -/
theorem weak_upper {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Ioc (0:ℝ) D,
      bushLamGap n d ≤ r^n := by
  obtain ⟨ε,hε,hm⟩ := eventual_margin hD
  obtain ⟨r,hr,hu⟩ := margin_upper hε
  refine ⟨r,hr,?_⟩
  filter_upwards [hm,hu] with n hh hl
  exact fun d hd => hl d hd.1 (hh d hd.2)

/-- The special size-dependent multiplier in Eq. (49) is included. -/
theorem equal_upper :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, bushLamGap n (1/((n:ℝ)+1)) ≤ r^n := by
  obtain ⟨r,hr,hu⟩ := weak_upper (D := 1/2) (by constructor <;> norm_num)
  refine ⟨r,hr,?_⟩
  filter_upwards [hu,eventually_ge_atTop 1] with n hh hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact hh _ ⟨by positivity,(div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
