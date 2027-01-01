/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ScalarAmplified
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The perfectly tuned parameter does not force a certain outcome at any finite length

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}


namespace Indication

/-- The scalar Gram factor lies strictly between one and the tuning denominator. -/
theorem gain_range {t : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hw : (scalarLists.rows t).weight ^ n ≤ 4) :
    1 < (1+t^2)^n ∧ (1+t^2)^n < 4 := by
  have ha : 1 < 1+t^2 := lt_add_of_pos_right _ (by positivity)
  have hb : 1+t^2 < (scalarLists.rows t).weight := by
    rw [scalar_weight ht.le,Tuning.denominator]
    linarith only [ht]
  exact ⟨one_lt_pow₀ ha hn.ne',
    lt_of_lt_of_le (pow_lt_pow_left₀ hb (zero_le_one.trans ha.le) hn.ne') hw⟩

/-- For every strictly positive duration in this example the indicator fails with
positive probability, even though the unitary needs no postselection to run. -/
theorem strict {t : ℝ} (ht : 0 < t) (hn : 0 < n) (hw : (scalarLists.rows t).weight ^ n ≤ 4)
    {X : Operator 2} (hx : IsDensityOperator X) :
    1/4 < measured false t n X ∧ measured true t n X < 1 := by
  have h := gain_range ht hn hw
  rw [measured_before ht.le hw hx,←sub_pos (a := 1),measured_after ht.le hw hx]
  have h₁ := sub_pos.mpr h.1
  have h₂ := sub_pos.mpr h.2
  exact ⟨div_lt_div_of_pos_right h.1 (by norm_num),by positivity⟩

/-- The strict counterexample persists at every positive length under the exact
algebraic tuning, independently of the misprint in Equation (70). -/
theorem tuned (hn : 0 < n) {X : Operator 2} (hx : IsDensityOperator X) :
    let t := scalarLists.duration n
    (1/(scalarLists.rows t).weight)^n = 1/4 ∧ 1/4 < measured false t n X ∧
      measured true t n X < 1 := by
  have hp : 0 < scalarLists.scale := by rw [scalar_scale]; exact one_pos
  have hw : (scalarLists.rows (scalarLists.duration n)).weight ^ n ≤ 4 := by
    rw [scalarLists.duration_eq hp hn,Tuning.target_pow hn]
  exact ⟨scalarLists.quarter hp hn,strict (scalarLists.duration_pos hp hn) hn hw hx⟩

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
