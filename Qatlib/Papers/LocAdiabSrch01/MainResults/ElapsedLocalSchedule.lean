/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
# Elapsed-time schedule and marked-Hamiltonian action

Inverting Eq. (18) of [RolandCerf2002] gives an explicit interpolation on elapsed
time. It starts at zero, ends at one at the exact workload and satisfies the
local rate equation throughout the run. In the source Hamiltonian
(H(t)=(1-s(t))H_0+s(t)H_m), the integrated coefficient of the marked term is
exactly half the elapsed time. The certificate concerns the interpolation and
the continuous-time resource.

[Fixed source, p. 3](https://arxiv.org/pdf/quant-ph/0107015v1#page=3).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Real Set MeasureTheory
open scoped Interval
open Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule

namespace Qatlib.Papers.LocAdiabSrch01.MainResults

/-- Angle obtained by shifting the elapsed-time coordinate to the midpoint. -/
def scheduleAngle (ε N t : ℝ) : ℝ :=
  (2 * ε * Real.sqrt (N - 1) / N) * t - Real.arctan (Real.sqrt (N - 1))

/-- The inverse interpolation from Eq. (18), expressed on elapsed time. -/
def elapsedLocalSchedule (ε N t : ℝ) : ℝ :=
  (1 + Real.tan (scheduleAngle ε N t) / Real.sqrt (N - 1)) / 2

/-- The analytic elapsed time is positive for a nondegenerate search. -/
theorem local_elapsed_time_pos {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N) :
    0 < localAdiabaticTime ε N := by
  have hNpos : 0 < N := by linarith
  have hr : 0 < Real.sqrt (N - 1) := Real.sqrt_pos.2 (by linarith)
  exact mul_pos (div_pos hNpos (mul_pos hε hr)) (Real.arctan_pos.2 hr)

private theorem schedule_angle_at_end {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N) :
    scheduleAngle ε N (localAdiabaticTime ε N) = Real.arctan (Real.sqrt (N - 1)) := by
  have hNpos : 0 < N := by linarith
  have hr : 0 < Real.sqrt (N - 1) := Real.sqrt_pos.2 (by linarith)
  unfold scheduleAngle localAdiabaticTime
  field_simp [hε.ne', hNpos.ne', hr.ne']
  ring

private theorem schedule_angle_bounds {ε N t : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (ht : t ∈ Icc 0 (localAdiabaticTime ε N)) :
    scheduleAngle ε N t ∈
      Icc (-Real.arctan (Real.sqrt (N - 1))) (Real.arctan (Real.sqrt (N - 1))) := by
  have hNpos : 0 < N := by linarith
  have hr : 0 < Real.sqrt (N - 1) := Real.sqrt_pos.2 (by linarith)
  have hcoef : 0 ≤ 2 * ε * Real.sqrt (N - 1) / N := by positivity
  constructor
  · unfold scheduleAngle
    linarith [mul_nonneg hcoef ht.1]
  · rw [← schedule_angle_at_end hε hN]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht.2 hcoef) _

private theorem schedule_angle_principal {ε N t : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (ht : t ∈ Icc 0 (localAdiabaticTime ε N)) :
    scheduleAngle ε N t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hb := schedule_angle_bounds hε hN ht
  exact ⟨lt_of_lt_of_le (by linarith [Real.arctan_lt_pi_div_two (Real.sqrt (N - 1))]) hb.1,
    lt_of_le_of_lt hb.2 (Real.arctan_lt_pi_div_two _)⟩

/-- The interpolation reaches its two prescribed boundary conditions. -/
theorem elapsed_schedule_endpoints {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N) :
    elapsedLocalSchedule ε N 0 = 0 ∧
      elapsedLocalSchedule ε N (localAdiabaticTime ε N) = 1 := by
  have hr : Real.sqrt (N - 1) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  constructor
  · simp [elapsedLocalSchedule, scheduleAngle, Real.tan_neg, hr]
  · norm_num [elapsedLocalSchedule, schedule_angle_at_end hε hN, hr]

/-- The clock stays in the interpolation interval throughout the run. -/
theorem elapsed_schedule_range {ε N t : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (ht : t ∈ Icc 0 (localAdiabaticTime ε N)) :
    elapsedLocalSchedule ε N t ∈ Icc 0 1 := by
  have hr : 0 < Real.sqrt (N - 1) := Real.sqrt_pos.2 (by linarith)
  have hT : 0 ≤ localAdiabaticTime ε N := (local_elapsed_time_pos hε hN).le
  have hb := schedule_angle_bounds hε hN ht
  have hin := schedule_angle_principal hε hN ht
  have hlo := schedule_angle_principal hε hN (t := 0) ⟨le_rfl, hT⟩
  have hhi := schedule_angle_principal hε hN (t := localAdiabaticTime ε N) ⟨hT, le_rfl⟩
  have h₀ : scheduleAngle ε N 0 ≤ scheduleAngle ε N t := by
    simpa [scheduleAngle] using hb.1
  have h₁ : scheduleAngle ε N t ≤ scheduleAngle ε N (localAdiabaticTime ε N) := by
    rw [schedule_angle_at_end hε hN]
    exact hb.2
  have htan := Real.strictMonoOn_tan.monotoneOn
  have hlow := div_le_div_of_nonneg_right (htan hlo hin h₀) hr.le
  have hhigh := div_le_div_of_nonneg_right (htan hin hhi h₁) hr.le
  have hend := elapsed_schedule_endpoints hε hN
  unfold elapsedLocalSchedule at hend ⊢
  exact ⟨by linarith [hend.1], by linarith [hend.2]⟩

private theorem schedule_gap_tangent {N s : ℝ} (hN : 1 < N) :
    gapSq N s = (1 + (Real.sqrt (N - 1) * (2 * s - 1)) ^ 2) / N := by
  have hNpos : 0 < N := by linarith
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ N - 1 by linarith)]
  unfold gapSq
  field_simp [hNpos.ne']
  ring

/-- The elapsed schedule solves the local-rate equation at every time in the run. -/
theorem elapsed_schedule_derivative {ε N t : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (ht : t ∈ Icc 0 (localAdiabaticTime ε N)) :
    HasDerivAt (elapsedLocalSchedule ε N) (localRate ε N (elapsedLocalSchedule ε N t)) t := by
  have hNpos : 0 < N := by linarith
  have hr : 0 < Real.sqrt (N - 1) := Real.sqrt_pos.2 (by linarith)
  have hangle : HasDerivAt (scheduleAngle ε N) (2 * ε * Real.sqrt (N - 1) / N) t := by
    unfold scheduleAngle
    simpa only [mul_one, id_eq] using (((hasDerivAt_id t).const_mul
      (2 * ε * Real.sqrt (N - 1) / N)).sub_const (Real.arctan (Real.sqrt (N - 1))))
  have hin := schedule_angle_principal hε hN ht
  have htan := (Real.hasDerivAt_tan_of_mem_Ioo hin).comp t hangle
  have h := ((htan.div_const (Real.sqrt (N - 1))).const_add 1).div_const 2
  have heq : Real.sqrt (N - 1) * (2 * elapsedLocalSchedule ε N t - 1) =
      Real.tan (scheduleAngle ε N t) := by
    unfold elapsedLocalSchedule
    field_simp [hr.ne']
    ring
  change HasDerivAt (fun x => (1 + (Real.tan ∘ scheduleAngle ε N) x /
    Real.sqrt (N - 1)) / 2) (localRate ε N (elapsedLocalSchedule ε N t)) t
  convert h using 1
  have htanForm : 1 / Real.cos (scheduleAngle ε N t) ^ 2 =
      1 + Real.tan (scheduleAngle ε N t) ^ 2 := by
    rw [one_div, ← Real.inv_one_add_tan_sq (Real.cos_pos_of_mem_Ioo hin).ne', inv_inv]
  unfold localRate
  rw [schedule_gap_tangent hN, heq, htanForm]
  field_simp [hr.ne', hNpos.ne']

/-- Reversing elapsed time exchanges the two Hamiltonian coefficients. -/
theorem elapsed_schedule_reflection {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N) (t : ℝ) :
    elapsedLocalSchedule ε N (localAdiabaticTime ε N - t) =
      1 - elapsedLocalSchedule ε N t := by
  have ha := schedule_angle_at_end hε hN
  have hangle : scheduleAngle ε N (localAdiabaticTime ε N - t) = -scheduleAngle ε N t := by
    unfold scheduleAngle at *
    rw [mul_sub]
    linarith
  unfold elapsedLocalSchedule
  rw [hangle, Real.tan_neg, neg_div]
  ring

/-- The exact marked-term action is half the duration. This is the integrated coefficient
of the marked projector in the source Hamiltonian. -/
theorem elapsed_schedule_marked_action {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N) :
    (∫ t in (0 : ℝ)..localAdiabaticTime ε N, elapsedLocalSchedule ε N t) =
      localAdiabaticTime ε N / 2 := by
  let T := localAdiabaticTime ε N
  have hT : 0 ≤ T := (local_elapsed_time_pos hε hN).le
  have hcont : ContinuousOn (elapsedLocalSchedule ε N) (Icc 0 T) :=
    fun t ht => (elapsed_schedule_derivative hε hN ht).continuousAt.continuousWithinAt
  have hin : IntervalIntegrable (elapsedLocalSchedule ε N) volume 0 T :=
    hcont.intervalIntegrable_of_Icc hT
  have hreflect : (∫ t in (0 : ℝ)..T, elapsedLocalSchedule ε N (T - t)) =
      ∫ t in (0 : ℝ)..T, elapsedLocalSchedule ε N t := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  have hswap (t : ℝ) : elapsedLocalSchedule ε N (T - t) = 1 - elapsedLocalSchedule ε N t :=
    elapsed_schedule_reflection hε hN t
  simp_rw [hswap] at hreflect
  rw [intervalIntegral.integral_sub intervalIntegrable_const hin,
    intervalIntegral.integral_const] at hreflect
  simp at hreflect
  linarith

/-- The complete interpolation contract gives both boundaries, the achieved local rate on
the closed run interval, and the exact continuous-time marked-term resource. -/
theorem elapsed_local_schedule_guarantee {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N) :
    let T := localAdiabaticTime ε N
    elapsedLocalSchedule ε N 0 = 0 ∧ elapsedLocalSchedule ε N T = 1 ∧
    (∀ t ∈ Icc 0 T, elapsedLocalSchedule ε N t ∈ Icc 0 1) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivAt (elapsedLocalSchedule ε N) (localRate ε N (elapsedLocalSchedule ε N t)) t) ∧
    (∫ t in (0 : ℝ)..T, elapsedLocalSchedule ε N t) = T / 2 :=
  ⟨(elapsed_schedule_endpoints hε hN).1, (elapsed_schedule_endpoints hε hN).2,
    fun _ ht => elapsed_schedule_range hε hN ht,
    fun _ ht => elapsed_schedule_derivative hε hN ht,
    elapsed_schedule_marked_action hε hN⟩

end Qatlib.Papers.LocAdiabSrch01.MainResults
