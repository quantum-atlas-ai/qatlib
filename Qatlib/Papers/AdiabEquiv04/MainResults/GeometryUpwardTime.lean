/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardDiagonals

@[expose] public section

/-!
# An interior upward movement is an actual identity gate of the arranged circuit

This connects the two geometrical clock slices of the movement in
[AharonovEtAl2007Adiabatic], arXiv v2, §4.4.2, to their consecutive
absolute times and to the equal logical prefixes of Figure 3.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.InteriorUpward

/-- The bounded clock index before this return step. -/
def beforeTime {n R : ℕ} (step : InteriorUpward n R) : Fin (clockLength n R + 1) :=
  roundTime step.round ⟨n + step.count - 1, by have := step.beforeLast; omega⟩

/-- The bounded clock index after this return step. -/
def afterTime {n R : ℕ} (step : InteriorUpward n R) : Fin (clockLength n R + 1) :=
  roundTime step.round ⟨n + step.count, by have := step.beforeLast; omega⟩

/-- The two consecutive clock indices differ by one. -/
theorem after_time_succ {n R : ℕ} (step : InteriorUpward n R) :
    step.afterTime.val = step.beforeTime.val + 1 := by
  change 2 * n * step.round.val + (n + step.count) =
    2 * n * step.round.val + (n + step.count - 1) + 1
  have := step.moreThanFirst
  omega

/-- The absolute time before the movement has the selected before shape. -/
theorem before_time_shape {n R : ℕ} (step : InteriorUpward n R) :
    clockShape step.beforeTime = step.beforeShape := by
  have hn : 0 < n := by have := step.beforeLast; omega
  unfold beforeTime
  rw [clock_shape_round hn]
  have hg : ¬ n + step.count - 1 ≤ n := by have := step.moreThanFirst; omega
  change (if n + step.count - 1 ≤ n then downShape step.round.val (n + step.count - 1)
    else upShape step.round.val (n + step.count - 1 - n)) = _
  rw [ite_eq_right hg]
  have hcount : n + step.count - 1 - n = step.count - 1 := by have := step.moreThanFirst; omega
  rw [hcount]
  rfl

/-- The absolute time after the movement has the selected after shape. -/
theorem after_time_shape {n R : ℕ} (step : InteriorUpward n R) :
    clockShape step.afterTime = step.afterShape := by
  have hn : 0 < n := by have := step.beforeLast; omega
  unfold afterTime
  rw [clock_shape_round hn]
  have hg : ¬ n + step.count ≤ n := by have := step.moreThanFirst; omega
  change (if n + step.count ≤ n then downShape step.round.val (n + step.count)
    else upShape step.round.val (n + step.count - n)) = _
  rw [ite_eq_right hg, Nat.add_sub_cancel_left]
  rfl

/-- The logical matrix of this return step in the actual arranged program is identity. -/
theorem gate_before_time_identity {n R : ℕ} (step : InteriorUpward n R) (C : ArrangedCircuit n R) :
    C.gateMatrixAt step.beforeTime.val = 1 := by
  have hk : n + step.count - 1 < 2 * n := by have := step.beforeLast; omega
  have hMul := Nat.mul_le_mul_left (2 * n) (show step.round.val + 1 ≤ R from step.round.isLt)
  rw [Nat.mul_succ] at hMul
  have ht : step.beforeTime.val < clockLength n R := by
    change 2 * n * step.round.val + (n + step.count - 1) < 2 * n * R
    omega
  rw [ArrangedCircuit.gateMatrixAt, dite_eq_left ht]
  apply C.round_up_identity
  change n ≤ (2 * n * step.round.val + (n + step.count - 1)) % (2 * n)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have := step.moreThanFirst
  omega

/-- As required by the original return step, the consecutive logical prefixes coincide. -/
theorem upward_prefix_eq {n R : ℕ} (step : InteriorUpward n R) (C : ArrangedCircuit n R) :
    C.prefixMatrix step.afterTime.val = C.prefixMatrix step.beforeTime.val := by
  rw [step.after_time_succ, ArrangedCircuit.prefixMatrix, step.gate_before_time_identity C, one_mul]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.InteriorUpward
