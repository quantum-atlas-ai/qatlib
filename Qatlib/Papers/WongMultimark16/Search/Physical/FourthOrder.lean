/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SeriesTest
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual real roots with fourth-order error control

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Limit of each of the trial endpoints. -/
theorem trial_limit (d a : ℝ) :
    Tendsto (fun m : ℕ => trial d (1/m) a) atTop (𝓝 (-2)) := by
  have ht : Continuous (fun x => trial d x a) := by unfold trial third; fun_prop
  have he : trial d 0 a = -2 := by norm_num [trial,third]
  rw [← he]
  exact (ht.tendsto 0).comp (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))

/-- Monotonicity in the proposed fourth-order coefficient. -/
theorem trial_le (d x : ℝ) (h : a ≤ b) : trial d x a ≤ trial d x b :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

/-- The actual background root has fourth coefficient 18d⁴. -/
theorem background_window (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, backgroundRoot d (1/m) ∈
      Icc (trial d (1/m) (fourthU d-a)) (trial d (1/m) (fourthU d+a)) := by
  have hl := (background_limit d (fourthU d-a)).eventually_const_lt (by linarith :
    0 < 2*(fourthU d-(fourthU d-a)))
  have hr := (background_limit d (fourthU d+a)).eventually_lt_const (by linarith :
    2*(fourthU d-(fourthU d+a)) < 0)
  have ht := (trial_limit d (fourthU d+a)).eventually_lt_const (by norm_num : (-2:ℝ) < -1)
  filter_upwards [hl,hr,ht,eventually_gt_atTop 0] with m h₁ h₂ h₃ hm
  have he : Continuous (background d (1/m)) := by unfold background; fun_prop
  have hs := intermediate_value_Icc' (trial_le d (1/m) (by linarith :
    fourthU d-a ≤ fourthU d+a)) he.continuousOn
  have hx : 0 < (1:ℝ)/m := by positivity
  have h₀ : 0 ∈ Icc (background d (1/m) (trial d (1/m) (fourthU d+a)))
      (background d (1/m) (trial d (1/m) (fourthU d-a))) := by
    rw [background_test,background_test]
    exact ⟨(mul_neg_of_pos_of_neg (pow_pos hx _) h₂).le,mul_nonneg (by positivity) h₁.le⟩
  obtain ⟨e,hu,hw⟩ := hs h₀
  rwa [← negative_root hd hx (by linarith [hu.2]) hw]

/-- Existence of an actual marked-block root with the independent
fourth coefficient 18d⁴+20d³. -/
theorem marked_window (d : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∃ e : ℝ, e < -1 ∧ marked d (1/m) e = 0 ∧
      e ∈ Icc (trial d (1/m) (fourthV d-a)) (trial d (1/m) (fourthV d+a)) := by
  have hl := (marked_limit d (fourthV d-a)).eventually_lt_const (by linarith :
    2*((fourthV d-a)-fourthV d) < 0)
  have hr := (marked_limit d (fourthV d+a)).eventually_const_lt (by linarith :
    0 < 2*((fourthV d+a)-fourthV d))
  have ht := (trial_limit d (fourthV d+a)).eventually_lt_const (by norm_num : (-2:ℝ) < -1)
  filter_upwards [hl,hr,ht,eventually_gt_atTop 0] with m h₁ h₂ h₃ hm
  have he : Continuous (marked d (1/m)) := by unfold marked cubic; fun_prop
  have hs := intermediate_value_Icc (trial_le d (1/m) (by linarith :
    fourthV d-a ≤ fourthV d+a)) he.continuousOn
  have hx : 0 < (1:ℝ)/m := by positivity
  have h₀ : 0 ∈ Icc (marked d (1/m) (trial d (1/m) (fourthV d-a)))
      (marked d (1/m) (trial d (1/m) (fourthV d+a))) := by
    rw [marked_test,marked_test]
    exact ⟨(mul_neg_of_pos_of_neg (pow_pos hx _) h₁).le,mul_nonneg (by positivity) h₂.le⟩
  obtain ⟨e,hu,hw⟩ := hs h₀
  exact ⟨e,hu.2.trans_lt h₃,hw,hu⟩

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
