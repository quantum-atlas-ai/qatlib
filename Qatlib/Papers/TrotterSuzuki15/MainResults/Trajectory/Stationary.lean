/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact orbit at a zero eigenvalue
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The matrix action is real-linear in the input state. -/
theorem onState_smul (v : Space I) (a : ℝ) (A : Matrix I I ℂ) :
    onState (a • v) A = a • onState v A := by
  rw [onState_eq,onState_eq,← Complex.coe_smul,← Complex.coe_smul,map_smul]

/-- A state annihilated by the total generator remains fixed at
every real time under the exact exponential. -/
theorem stationary {H : Matrix I I ℂ} {v : Space I} (h : onState v H = 0) (s : ℝ) :
    orbit H v s = v := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • H)).mapL (onState v)
  rw [orbit,← hs.tsum_eq,tsum_eq_single 0]
  · simp [onState_one]
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    rw [map_smul,pow_succ,onState_mul,map_smul,h,smul_zero,onState_eq,map_zero,smul_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
