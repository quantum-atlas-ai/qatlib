/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ModeRecovery
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eigenstate directions at the final resonance

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- At the final rate the ideal directions are the marked uniform state
plus and minus the uniform active-row state. -/
theorem Layout.last_directions (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (hs : OneMarkedDirection F) (ha : 0 < a) (hc : a ≤ 1/4)
    (ht : lastCoupling m k ≤ 1/2) (hr : 8*ρ m ≤ a*Real.sqrt k*a) :
    Directions (generator F (1/m)) (-1) (lastCoupling m k) (a*lastCoupling m k) a
      (uniform F) (uniform (rows R)) := by
  have hi : ‖op (oracle F) (uniform (rows R))‖ ≤ lastCoupling m k := by
    rw [h.projection hk,norm_smul,Complex.norm_real,Real.norm_eq_abs,(h.mark_norms hk hp).1,
      mul_one,lastCoupling,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le)]
  have ho : ‖op (oracle F) (uniform F)‖ = 1 := by
    have he := (h.mark_norms hk hp).1
    rw [uniform] at he ⊢
    rw [map_smul,included (show F ⊆ F from le_rfl),he]
  have hx := pair_size (contract F) ho (a := 0) (b := 0)
    (show ‖uniform (rows R)-uniform (rows R)‖ ≤ 0 by simp)
    (show ‖uniform F-uniform F‖ ≤ 0 by simp) hi (by simpa using ht)
  rw [add_comm (uniform (rows R)),norm_sub_rev] at hx
  have he : (m:ℝ)*(1/m) = 1 := mul_one_div_cancel (by positivity)
  have hd : 0 < lastCoupling m k := mul_pos (by positivity) (rho_pos hm)
  have h₁ : 2*(1/(m:ℝ)) ≤ lastCoupling m k := by
    have ht' : a*Real.sqrt k*a ≤ Real.sqrt k := by
      rw [mul_right_comm,← sq]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by nlinarith)
    rw [← rho_sq,lastCoupling,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [rho_pos hm]) (rho_pos hm).le
  obtain ⟨h₂,h₃⟩ := h.last_bounds hm hp hk
  have ht' : 4*(2*(ρ m)^2) ≤ a*lastCoupling m k*a := by
    have hρ := rho_pos hm
    unfold lastCoupling
    linear_combination ρ m * hr
  have hx₁ : ‖shifted F (1/m) (uniform F) + (lastCoupling m k:ℂ) • uniform (rows R)‖ ≤
      2*(ρ m)^2 := by rwa [shifted_eq,he]
  have hx₂ : ‖shifted F (1/m) (uniform (rows R)) + (lastCoupling m k:ℂ) • uniform F‖ ≤
      2*(ρ m)^2 := by rwa [shifted_eq,he]
  have hu := hs.recover hm (by rw [h.count]; positivity)
    (by positivity : (0:ℝ) < 1/m) hd (Or.inr ⟨h₁,by linarith⟩)
    (fun S _ hf => S.smul_mem _ hf) hx hx₁ hx₂ ha hc (by linarith : a < 1/2) ht'
  rwa [he] at hu

/-- The estimates are uniform in the number and placement of the active rows. -/
theorem final_directions (hk : 0 < k) (ha : 0 < a) (hc : a ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : Finset (Label m)) (F : Finset (Vertex m)),
    0 < R.card → Layout R F k → OneMarkedDirection F →
    Directions (generator F (1/m)) (-1) (lastCoupling m k) (a*lastCoupling m k) a
      (uniform F) (uniform (rows R)) := by
  have ht := rho_limit.const_mul (Real.sqrt k)
  have hr := rho_limit.const_mul 8
  rw [mul_zero] at ht hr
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hr.eventually_lt_const (by positivity : 0 < a*Real.sqrt k*a)] with m hm hs he
  exact fun R F hp h hv => h.last_directions hm hp hk hv ha hc hs.le he.le

end Qatlib.Papers.WongMultimark16.Search.Physical
