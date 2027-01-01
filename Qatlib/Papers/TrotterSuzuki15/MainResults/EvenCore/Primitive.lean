/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Basis
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.PacketOps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A compact primitive for each test of total integral zero
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory


/-- A compact packet vanishes outside a bounded interval. -/
theorem bounds (f : Packet) :
    ∃ a b : ℝ, a < b ∧ ∀ x : ℝ, f x ≠ 0 → a < x ∧ x < b := by
  have hc : IsCompact (tsupport f) := f.compact
  obtain ⟨R,hR,he⟩ := hc.isBounded.subset_closedBall_lt (0:ℝ) 0
  refine ⟨-R-1,R+1,by linarith,fun x hx => ?_⟩
  have hh := Metric.mem_closedBall.mp (he (subset_tsupport f hx))
  rw [Real.dist_eq,sub_zero,abs_le] at hh
  constructor <;> linarith [hh.1,hh.2]

/-- The integral from a fixed base point has the ordinary
derivative of a primitive at every point. -/
theorem primitive_derivative (f : Packet) (a x : ℝ) :
    HasDerivAt (fun y => ∫ u in a..y, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (f.smooth.continuous.intervalIntegrable _ _) (f.smooth.continuous.stronglyMeasurableAtFilter _ _)
    f.smooth.continuous.continuousAt

/-- Vanishing total integral permits a primitive within the
same smooth compactly supported test space. -/
theorem primitive (f : Packet) (hz : (∫ x, f x) = 0) :
    ∃ v : Packet, diff v = f := by
  obtain ⟨a,b,ha,hb⟩ := bounds f
  let F := fun y => ∫ x in a..y, f x
  have hd : deriv F = (f : ℝ → ℂ) := funext fun x => (primitive_derivative f a x).deriv
  have hh : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv,hd]
    exact ⟨fun x => (primitive_derivative f a x).differentiableAt,f.smooth⟩
  have hc : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun x hx => ?_
    by_cases h : a ≤ x
    · have he : b < x := lt_of_not_ge (fun h' => hx ⟨h,h'⟩)
      have hs : Function.support f ⊆ Ioc a x :=
        fun y hy => ⟨(hb y hy).1,((hb y hy).2.trans he).le⟩
      exact (intervalIntegral.integral_eq_integral_of_support_subset hs).trans hz
    have he := lt_of_not_ge h
    have hf : EqOn (f : ℝ → ℂ) (fun _ => 0) (uIcc a x) := by
      rw [uIcc_of_ge he.le]
      intro y hy
      exact not_ne_iff.mp fun hy' => (hb y hy').1.not_ge hy.2
    unfold F
    rw [intervalIntegral.integral_congr hf]
    simp
  refine ⟨packet F hh hc,?_⟩
  exact Packet.ext (fun x => congrFun hd x)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
