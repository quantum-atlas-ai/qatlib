/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Input
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Relative
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Target
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual motion tracks the two opposite peak phases
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ}

/-- The common observation time for every gauge scale. -/
def clock : ℝ := π/4

/-- The observation time is bounded by fixed positive constants. -/
theorem clock_range : 1/2 ≤ clock ∧ clock ≤ 1 :=
  ⟨by unfold clock; linarith [Real.pi_gt_three],by unfold clock;linarith [Real.pi_lt_four]⟩

/-- The ideal phase at any peak center. -/
def center (a : ℝ) := Complex.exp (((clock*a:ℝ):ℂ)*Complex.I)

/-- The ideal phases at the two centers differ by exactly i. -/
theorem relative_phase : center 1 = center (-1) * Complex.I := by
  have he : Complex.exp ((π:ℂ)/2*Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  conv_rhs => arg 2;rw [← he]
  rw [center,center,← Complex.exp_add]
  congr 1
  unfold clock
  push_cast
  ring

/-- Deviation from the ideal constant phase on a single small
peak is at most one hundredth. -/
theorem single_error {a : ℝ} (hn : ‖f‖ = 1)
    (h : ∀ x, f x ≠ 0 → |x-a| ≤ 1/300) :
    ‖evolve id contDiff_id clock f - center a • f‖ ≤ 1/100 := by
  suffices ‖evolve id contDiff_id clock f - center a • f‖ ≤ (1/100)*‖f‖ by
    rwa [hn,mul_one] at this
  refine Packet.dominated (by norm_num) fun x => ?_
  rw [sub_eval,evolve_eval,id_eq,complex_eval,← sub_mul,norm_mul]
  by_cases hx : f x = 0
  · rw [hx,norm_zero,mul_zero,mul_zero]
  have he : |clock*x-clock*a| ≤ 1/300 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith [clock_range.1] : 0 ≤ clock)]
    exact (mul_le_of_le_one_left (abs_nonneg _) clock_range.2).trans (h x hx)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (by linarith :
    2*|clock*x-clock*a| ≤ 1/100)) (norm_nonneg _)
  exact Positive.phase_difference _ _ (by linarith)

/-- At the common observation time the actual target has a
quarter-turn relative phase up to an error at most 1/50. -/
theorem two_error (hd : 0 < δ) (hb : δ ≤ 1) :
    ‖evolve id contDiff_id clock (both hd hb).val - center (-1) • contrast hd‖ ≤ 1/50 := by
  have ha := single_error (a := 1) (packet_norm hd) (fun x hx =>
    le_of_not_gt fun h => hx (packet_zero hd (by linarith)))
  have hc := single_error (a := -1) (partner_norm hd) (by
    intro x hx
    rw [sub_neg_eq_add]
    exact le_of_not_gt fun h => hx (partner_zero hd (by linarith)))
  rw [both_eval,map_add,contrast,smul_add,← mul_smul,← relative_phase,add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
