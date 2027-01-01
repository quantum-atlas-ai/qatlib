/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Differences
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.PhaseDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform finite differences on a smaller test interval
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- A smaller packet staying within the plateau even after
any translation by half its original inner radius. -/
def interior (b : ContDiffBump (0:ℝ)) : ContDiffBump (0:ℝ) :=
  ⟨b.rIn/4,b.rIn/2,by have := b.rIn_pos;positivity,by linarith [b.rIn_pos]⟩

/-- Every test packet has strictly positive norm. -/
theorem packet_pos (b : ContDiffBump (0:ℝ)) : 0 < ‖cutoff b‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hx := congrArg (fun f : Packet => f 0) he
  have hh : b 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rw [dist_self];exact b.rIn_pos.le))
  simp only [cutoff_eval,hh,Complex.ofReal_one,zero_eval] at hx
  exact one_ne_zero hx

/-- A uniform comparison of the small and large testing
packets at two displaced arguments. -/
theorem inside_bound (b : ContDiffBump (0:ℝ)) {s : ℝ} (hs : |s| ≤ b.rIn/2) (x : ℝ) :
    ‖cutoff (interior b) x‖ ≤ ‖cutoff b (x+s)‖ := by
  by_cases hx : |x| ≤ b.rIn/2
  · have he : b (x+s) = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
      linarith [abs_add_le x s]
    simp only [cutoff_eval,he,Complex.ofReal_one,norm_one,Complex.norm_real,
      Real.norm_of_nonneg (interior b).nonneg]
    exact (interior b).le_one
  have hh : interior b x = 0 := by
    apply (interior b).zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact (not_le.mp hx).le
  rw [cutoff_eval,hh,Complex.ofReal_zero,norm_zero]
  exact norm_nonneg _

/-- Translating a phase uniformly over a neighborhood preserves
its small error when tested on the inner packet. -/
theorem shift_error (b : ContDiffBump (0:ℝ)) (P : ℝ[X])
    {s : ℝ} (hs : |s| ≤ b.rIn/2) : error (taylor s P) (cutoff (interior b)) ≤
      error P (cutoff b) := by
  rw [error,error,← (translation s).norm_map (kick P (cutoff b)-cutoff b)]
  apply Packet.mono
  intro x
  rw [sub_eval,kick_apply,taylor_eval,translation_eval,sub_eval,kick_apply,
    ← sub_one_mul,← sub_one_mul,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (inside_bound b hs x) (norm_nonneg _)

/-- Every sufficiently small spatial increment of a phase has
error at most twice its original error, uniformly in the shift. -/
theorem difference_error (b : ContDiffBump (0:ℝ)) (P : ℝ[X])
    {s : ℝ} (hs : |s| ≤ b.rIn/2) :
    error (changeBy P s) (cutoff (interior b)) ≤ 2*error P (cutoff b) := by
  have he := shift_error b P (s := 0) (by rw [abs_zero];linarith [b.rIn_pos])
  rw [taylor_zero] at he
  rw [two_mul]
  exact (sub_le _ _ _).trans (add_le_add (shift_error b P hs) he)

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
