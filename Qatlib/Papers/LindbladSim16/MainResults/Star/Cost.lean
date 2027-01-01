/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Timing
public import Qatlib.Papers.LindbladSim16.MainResults.Star.Trace

@[expose] public section

/-!
# An explicit integer budget and two-sided duration estimate

The upper and lower durations here describe the chosen Figure 1
schedule. They do not assert optimality over alternative methods.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}


variable (S : Spec D m)


variable {ε : ℝ}

/-- Positive step count for arbitrary duration and tolerance. -/
def budget (t ε : ℝ) := ⌊676 * (t*S.size)^3 / ε^2⌋₊ + 1

theorem budget_pos (t ε : ℝ) : 0 < budget S t ε := Nat.succ_pos _

theorem count (ht : 0 ≤ t) (ε : ℝ) :
    676 * (t*S.size)^3 / ε^2 ≤ budget S t ε ∧
      (budget S t ε:ℝ) ≤ 676 * (t*S.size)^3 / ε^2 + 1 := by
  have hs := S.size_nonneg
  rw [budget,Nat.cast_succ]
  exact ⟨(Nat.lt_floor_add_one _).le,add_le_add_left (Nat.floor_le (by positivity)) _⟩

theorem accurate (ht : 0 ≤ t) (hε : 0 < ε) :
    finiteDiamondNorm ((reset S t (budget S t ε)).map - S.flow t ht) ≤ ENNReal.ofReal ε :=
  sufficient S ht hε (budget_pos S t ε) (count S ht ε).1

/-- The total J time is within √t of the continuous estimate. -/
theorem cost (ht : 0 ≤ t) (hε : 0 < ε) :
    let u := 26 * t^2 * (Real.sqrt S.size)^3 / ε
    u ≤ duration t (budget S t ε) ∧ duration t (budget S t ε) ≤ u + Real.sqrt t := by
  intro u
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : u^2 = (676 * (t*S.size)^3 / ε^2) * t := by
    unfold u
    rw [div_pow,mul_pow,←pow_mul,mul_comm 3,pow_mul,Real.sq_sqrt S.size_nonneg]
    ring
  obtain ⟨h₁,h₂⟩ := count S ht ε
  rw [duration_eq ht (budget_pos S t ε)]
  constructor
  · exact Real.le_sqrt_of_sq_le (hh.le.trans (mul_le_mul_of_nonneg_right h₁ ht))
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq,hh,Real.sq_sqrt ht]
    linarith only [mul_le_mul_of_nonneg_right h₂ ht,mul_nonneg hu (Real.sqrt_nonneg t)]

end Qatlib.Papers.LindbladSim16.MainResults.Star
