/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexControl
public import Qatlib.Papers.Connectivity14.MainResults.SimplexComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common first-stage resonance for both rates in the paper

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- The main text uses c=0. The supplemental positive root uses a
correction between zero and one in the inverse jumping rate. -/
def allowed (m : ℕ) (γ c : ℝ) :=
  0 ≤ c ∧ c ≤ 1 ∧ γ*((m:ℝ)/2+c) = 1

/-- The main-text value 2/M lies in the allowed range. -/
theorem leading_rate (hm : 0 < m) : allowed m (2/(m:ℝ)) 0 := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨le_rfl,zero_le_one,?_⟩
  field_simp
  ring

/-- The radical in the supplemental calculation solves a quadratic. -/
theorem exact_rate (hm : 0 < m) :
    0 < gammaC1 m ∧ (m:ℝ)*(gammaC1 m)^2 + m*gammaC1 m = 2 := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have he := gammaC1_key m hn
  have hs : (2*(m:ℝ)*gammaC1 m + m)^2 = (m:ℝ)*(m+8) := by
    rw [he,Real.sq_sqrt (by positivity)]
  constructor
  · have ht : (m:ℝ) < Real.sqrt ((m:ℝ)*(m+8)) := by
      nlinarith [Real.sqrt_nonneg ((m:ℝ)*(m+8)),
        Real.sq_sqrt (show 0 ≤ (m:ℝ)*(m+8) by positivity)]
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le h]
  · apply mul_left_cancel₀ (by positivity : 4*(m:ℝ) ≠ 0)
    linear_combination hs

/-- The precise supplemental rate fits the same physical bound. -/
theorem supplemental_rate (hm : 0 < m) :
    allowed m (gammaC1 m) ((m:ℝ)*gammaC1 m/2) := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hp,he⟩ := exact_rate hm
  refine ⟨by positivity,?_,?_⟩
  · nlinarith [mul_nonneg hn.le (sq_nonneg (gammaC1 m))]
  · linear_combination he/2

/-- Both rates are bounded by 2/M. -/
theorem rate_le (hm : 0 < m) (h : allowed m γ c) : 0 < γ ∧ γ ≤ 2*(ρ m)^2 := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hl,_,he⟩ := h
  have hg : 0 < γ := by
    by_contra! ho
    linarith [mul_nonpos_of_nonpos_of_nonneg ho (show 0 ≤ (m:ℝ)/2+c by positivity)]
  refine ⟨hg,?_⟩
  rw [rho_sq,← mul_div_assoc,le_div_iff₀ hn]
  linarith [mul_nonneg hg.le hl]

/-- Mγ/2 differs from one by at most 2/M, including for the exact root. -/
theorem ratio_error (hm : 0 < m) (h : allowed m γ c) :
    |γ/(2/(m:ℝ))-1| ≤ 2*(ρ m)^2 := by
  obtain ⟨hp,hu⟩ := rate_le hm h
  obtain ⟨hl,hh,he⟩ := h
  have hr : γ/(2/(m:ℝ))-1 = -(γ*c) := by rw [div_div_eq_mul_div]; linarith
  rw [hr,abs_neg,abs_of_nonneg (mul_nonneg hp.le hl)]
  exact (mul_le_of_le_one_right hp.le hh).trans hu

/-- In particular the first critical parameter is asymptotic to 2/M. -/
theorem rate_limit :
    Tendsto (fun m : ℕ => gammaC1 m / (2/(m:ℝ))) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun m => 2*(ρ m)^2) atTop (𝓝 0) := by
    simpa using (rho_limit.pow 2).const_mul (2:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  refine (eventually_gt_atTop 0).mono fun m hm => ?_
  rw [Real.norm_eq_abs]
  exact ratio_error hm (supplemental_rate hm)

/-- Mismatch of coupling at the exact stopping time. -/
theorem mismatch (hm : 0 < m) (h : allowed m γ c) :
    |2*(ρ m)^3 - γ*ρ m| ≤ 4*(ρ m)^4 := by
  obtain ⟨hp,hu⟩ := rate_le hm h
  obtain ⟨hl,hh,he⟩ := h
  have hr := rho_pos hm
  have eq : 2*(ρ m)^3 - γ*ρ m = 2*(γ*c)*(ρ m)^3 := by
    linear_combination -2*(ρ m)^3 * he + γ*ρ m * rho_square hm
  rw [eq,abs_of_nonneg (by positivity)]
  have hc := (mul_le_of_le_one_right hp.le hh).trans hu
  have hq := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le 3)
  have ht := mul_le_of_le_one_right (pow_nonneg hr.le 4) (rho_le hm)
  linarith

/-- The first time in the paper is exact at the selected comparison rate. -/
theorem first_clock (hm : 0 < m) : 2*(ρ m)^3*simplexTime1 m = Real.pi/2 := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have he : 2*(ρ m)^3 = stage1Gap m := by
    rw [pow_succ,rho_sq,stage1Gap,ρ]
    field_simp
  rw [he,simplex_stage1_gap_mul_time _ hn]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
