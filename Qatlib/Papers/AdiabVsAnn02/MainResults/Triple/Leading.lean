/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.LocalCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The leading profile is smooth with a unique strictly left global minimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Annealing Finset Matrix Coherent Tunneling

namespace Example
variable {n w : ℕ} {u d s : ℝ}

open Filter Annealing.Barrier

/-- Polynomial leading cost at exponent five. -/
def profile (u : ℝ) := u^2*(6*(1-u)^3+u^3)

/-- The leading profile is continuous even at both endpoints. -/
theorem continuous : Continuous profile := by unfold profile; fun_prop

/-- Strictly negative central derivative as in Eq. (27). -/
theorem slope : HasDerivAt profile (-1/16) (1/2) := by
  have h := hasDerivAt_id' (1/2:ℝ)
  convert! (h.pow 2).mul ((((hasDerivAt_const (1/2:ℝ) (1:ℝ)).sub h).pow 3).const_mul 6 |>.add
    (h.pow 3)) using 1
  norm_num

/-- Only the zero endpoint minimizes the leading cost. -/
theorem unique : IsMinOn profile (Set.Icc (0:ℝ) 1) 0 ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, IsMinOn profile (Set.Icc (0:ℝ) 1) u → u = 0 := by
  have hz : profile 0 = 0 := by norm_num [profile]
  constructor
  · intro x hx
    rw [hz]
    change 0 ≤ profile x
    have hp := hx.1
    have hh := sub_nonneg.mpr hx.2
    unfold profile
    positivity
  · intro x hx h
    have h₀ : profile x ≤ 0 := (h (Set.left_mem_Icc.mpr zero_le_one)).trans_eq hz
    rcases hx.1.eq_or_lt with he|he
    · exact he.symm
    have hh := sub_nonneg.mpr hx.2
    exact (h₀.not_gt (show 0 < profile x by unfold profile; positivity)).elim

/-- The discarded term is explicit on every physical layer. -/
theorem difference (hn : 0 < n) (hw : w ≤ n) :
    cost n w - (n:ℝ)^5*profile ((w:ℝ)/n) =
      -((w:ℝ)*(6*((n:ℝ)-w)^3+(w:ℝ)^3)) := by
  rcases Nat.eq_zero_or_pos w with h|h
  · simp [h,cost,count,profile]
  unfold cost count profile
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hw,Nat.cast_one]
  field_simp
  ring

/-- Uniform expansion with the precise O(n⁴) remainder required by Eq. (27). -/
theorem expansion : Expansion cost 5 profile := by
  refine ⟨7,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro w hw
  have h₁ : (w:ℝ) ≤ n := by exact_mod_cast hw
  have h₂ := sub_nonneg.mpr h₁
  have h₃ : (n:ℝ)-w ≤ n := sub_le_self _ (Nat.cast_nonneg w)
  rw [show (5:ℝ)-1 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,difference hn hw,abs_neg,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n:ℝ)*(6*(n:ℝ)^3+(n:ℝ)^3) := by gcongr
    _ = _ := by ring

end Example

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
