/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Maximum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strictly positive convergent source criterion
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- The exact source series at second order has precisely one
nonzero term at each positive duration. -/
theorem series_value {t : ℝ} (ht : 0 ≤ t) :
    Converges 2 4 1 t (maximum terms (waves 0) mixed t) ∧
    budget 2 4 1 t (maximum terms (waves 0) mixed t) = 2048*t^3*scale := by
  let f := fun i : ℕ =>
    (factor 4 (2+i) * 4 / 1)^(2+i) * t^(2+i+1) * maximum terms (waves 0) mixed t (2+i)
  have hz (i) (hi : i ≠ 0) : f i = 0 := by simp only [f,profile ht,ite_eq_right hi,mul_zero]
  have he := hasSum_single 0 hz
  constructor
  · simpa only [f,Converges,Nat.cast_ofNat,Nat.cast_one] using he.summable
  have hh : budget 2 4 1 t (maximum terms (waves 0) mixed t) =
      2*(4:ℝ)^2 * f 0 := by
    simpa only [budget,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun z : ℝ => 2*4^2*z) he.tsum_eq
  rw [hh]
  dsimp only [f]
  rw [profile ht]
  norm_num [factor]
  ring

/-- Both the first relevant measured bracket and the actual
numerical test are strictly positive. The same r=1 already
passes the test at time π/2 and precision 1/20. -/
theorem test_passes :
    let t := Real.pi/2
    let b := maximum terms (waves 0) mixed t
    0 < b 2 ∧ Converges 2 4 1 t b ∧
      0 < budget 2 4 1 t b ∧ budget 2 4 1 t b ≤ 1/20 := by
  have h : 0 < Real.pi/2 := by positivity
  have hb := series_value h.le
  have ha : maximum terms (waves 0) mixed (Real.pi/2) 2 = scale := profile h.le 0
  dsimp only
  rw [ha,hb.2]
  refine ⟨by norm_num [scale],hb.1,by unfold scale;positivity,?_⟩
  have hh : Real.pi/2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hc := pow_le_pow_left₀ h.le hh 3
  unfold scale
  linarith

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
