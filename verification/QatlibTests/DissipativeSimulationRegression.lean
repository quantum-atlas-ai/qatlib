/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Dissipative15.Mixtures
import Qatlib.Papers.Dissipative15.Truncation
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.Dissipative15
open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QatlibTests.DissipativeSimulationRegression

private noncomputable def seed : MState Bool := MState.pure (_root_.Ket.basis false)

example (X : Matrix Bool Bool ℂ) :
    (Dilation.ancillaChannel seed (1 : Matrix.unitaryGroup (Bool × Bool) ℂ)).map X = X := by
  rw [Dilation.ancilla_channel_apply]
  change Matrix.traceRight ((1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
    (Dilation.appendState seed).map X * (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)ᴴ) = X
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  change (∑ a : Bool, (Dilation.appendState seed).map X (i, a) (j, a)) = X i j
  simp only [Dilation.append_state_entry, ← Finset.mul_sum]
  change X i j * seed.m.trace = X i j
  rw [seed.tr', mul_one]

example (U V : Matrix.unitaryGroup (Bool × Bool) ℂ) (X : Matrix Bool Bool ℂ) :
    ((Dilation.ancillaChannel seed U).map X - (Dilation.ancillaChannel seed V).map X).traceNorm ≤
      2 * ‖U.val - V.val‖ * X.traceNorm :=
  Dilation.reduced_unitary_trace_error seed CPTPMap.traceRight U V X

private noncomputable def resetChannel : CPTPMap Bool Bool ℂ := CPTPMap.replacement seed

example :
    let σ := MState.pure (_root_.Ket.basis (default : Bool × Bool))
    let R : CPTPMap (Bool × (Bool × Bool)) Bool ℂ :=
      CPTPMap.traceLeft.compose CPTPMap.traceLeft
    ∃ U : Matrix.unitaryGroup (Bool × (Bool × Bool)) ℂ,
      resetChannel = Dilation.reducedUnitary σ R U :=
  Dilation.target_has_unitary_simulation resetChannel

private noncomputable def weights (_ : Bool) : ℝ := 1 / 2
private theorem weights_nonneg (b : Bool) : 0 ≤ weights b := by norm_num [weights]
private theorem weights_sum : ∑ b, weights b = 1 := by norm_num [weights, Fintype.sum_bool]

example (X : Matrix Bool Bool ℂ) :
    ((Mixtures.convexChannel weights weights_nonneg weights_sum
      (fun b => if b then resetChannel else CPTPMap.id)).map X).trace = X.trace :=
  (Mixtures.convex_channel_cptp weights weights_nonneg weights_sum
    (fun b => if b then resetChannel else CPTPMap.id)).2 X

example (err : ℕ → ℝ → ℝ)
    (hint : ∀ n t, t ∈ Set.Icc 0 1 → IntervalIntegrable (err n) volume 0 t)
    (hbase : ∀ t ∈ Set.Icc 0 1, err 0 t ≤ 1 * t / 2)
    (hstep : ∀ n t, t ∈ Set.Icc 0 1 →
      err (n + 1) t ≤ ∫ s in (0 : ℝ)..t, 1 * err n s) :
    err 2 1 ≤ 1 / 12 := by
  have h := Truncation.volterra_factorial_remainder 1 1 (by norm_num) err hint hbase hstep 2 1
    (by constructor <;> norm_num)
  norm_num [Nat.factorial] at h
  exact h

end QatlibTests.DissipativeSimulationRegression
