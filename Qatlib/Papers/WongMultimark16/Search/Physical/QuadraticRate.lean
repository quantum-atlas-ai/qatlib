/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.RatePrecision
public import Qatlib.Papers.WongMultimark16.Search.Physical.StarCrossing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expanding the exact crossing rates at the spectral scale

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

open Qatlib.Papers.WongMultimark16

/-- Any nonnegative branch with the indicated quadratic equation
has a controlled second term. -/
theorem quadratic {f : ℕ → ℝ} (hd : 0 < d)
    (hf : ∀ m : ℕ, 0 < m → 0 ≤ f m ∧ (m:ℝ)*(m*f m-a) = -d*(m*f m)^2) :
    Expanded a (-d*a^2) f := by
  have ht : Tuned a f := by
    have he := rho_limit.mul_const (d*a^2)
    rw [zero_mul] at he
    unfold Tuned
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ he
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    obtain ⟨h,hq⟩ := hf m hm
    have hs : 0 ≤ m*f m := by positivity
    have hb : m*f m ≤ a := by
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (by positivity : (0:ℝ) < m)
      rw [hq]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg _)
    rw [Real.norm_eq_abs,← size_rho,mul_comm (m:ℝ) (ρ m),mul_assoc,hq,abs_mul,
      abs_of_pos (rho_pos hm),neg_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ d*(m*f m)^2)]
    gcongr
    exact (rho_pos hm).le
  have he := (Tendsto.mul ht (ht.scaled.add_const a)).const_mul (-d)
  rw [zero_mul,mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [(hf m hm).2]
  ring

/-- The radicals in A.1 and A.2 give the shift +(k+1)²/M. -/
theorem radical (ha : 0 ≤ a) :
    Expanded (a+1) (-(a+1)^2) (fun m => firstStageRate m a) := by
  rw [show -(a+1)^2 = -(1:ℝ)*(a+1)^2 by ring]
  apply quadratic (by norm_num)
  intro m hm
  have hx : 0 < (m:ℝ) := by positivity
  refine ⟨(crossing_pos hx ha).le,?_⟩
  have he := first_stage_rate_error m a hx ha
  field_simp at he
  linear_combination -(m:ℝ)*he

/-- The exact radical for the higher-dimensional marked blocks has
the same physical energy correction as the polynomial truncation. -/
theorem higher (hd : 0 < d) :
    Expanded 2 (-2*d) (fun m => exactRate d (1/m)/m) := by
  rw [show -2*d = -(d/2)*2^2 by ring]
  apply quadratic (by positivity)
  intro m hm
  have hx : 0 < (1:ℝ)/m := by positivity
  have he := (exact_rate hd hx).2.1
  refine ⟨by unfold exactRate; positivity,?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  field_simp at he
  linarith

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
