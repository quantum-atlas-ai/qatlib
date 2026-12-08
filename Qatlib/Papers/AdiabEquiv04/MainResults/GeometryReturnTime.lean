/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnStep

@[expose] public section

/-!
# The absolute clock of the full upward return

The adjacent shapes in the first, middle and last upward steps of
arXiv:quant-ph/0405098v2, §4.4.2, occur at consecutive absolute
times. The last return step lands at the beginning of the next
column, including the terminal column of the lattice.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ReturnStep

/-- The bounded within-round clock offset before an upward move. -/
def beforeOffset {n R : ℕ} (s : ReturnStep n R) : Fin (2 * n) :=
  ⟨n + s.count - 1, by have := s.countLe; have := s.height; omega⟩

/-- The bounded absolute time before this upward move. -/
def beforeTime {n R : ℕ} (s : ReturnStep n R) : Fin (clockLength n R + 1) :=
  roundTime s.round s.beforeOffset

/-- The source time before a movement is strictly before the last clock time. -/
theorem before_time_lt {n R : ℕ} (s : ReturnStep n R) :
    s.beforeTime.val < clockLength n R := by
  have hk := s.beforeOffset.isLt
  have hMul := Nat.mul_le_mul_left (2 * n) (show s.round.val + 1 ≤ R from s.round.isLt)
  rw [Nat.mul_succ] at hMul
  change 2 * n * s.round.val + s.beforeOffset.val < 2 * n * R
  omega

/-- The bounded absolute time after this upward move, allowing the next column. -/
def afterTime {n R : ℕ} (s : ReturnStep n R) : Fin (clockLength n R + 1) :=
  ⟨s.beforeTime.val + 1, Nat.succ_lt_succ s.before_time_lt⟩

/-- The first return starts on the completed downward slice, and the next return starts within the upward stage. -/
theorem before_time_shape {n R : ℕ} (s : ReturnStep n R) :
    clockShape s.beforeTime = s.beforeShape := by
  have hn := s.height
  have hp := s.countPos
  unfold beforeTime
  rw [clock_shape_round (by omega)]
  change (if n + s.count - 1 ≤ n then downShape s.round.val (n + s.count - 1)
    else upShape s.round.val (n + s.count - 1 - n)) = _
  by_cases h : s.count = 1
  · rw [beforeShape, h, show n + 1 - 1 = n by omega, show 1 - 1 = 0 by decide,
      ite_eq_left le_rfl, up_zero_eq_down_full]
  · have hcount : n + s.count - 1 - n = s.count - 1 := by omega
    rw [ite_eq_right (show ¬ n + s.count - 1 ≤ n by omega), hcount]
    rfl

/-- The final return enters the next downward column, with no artificial terminal within-round offset. -/
theorem after_time_shape {n R : ℕ} (s : ReturnStep n R) :
    clockShape s.afterTime = s.afterShape := by
  have hn := s.height
  have hp := s.countPos
  have hk := s.countLe
  by_cases h : s.count = n
  · have ha : s.afterTime.val = 2 * n * (s.round.val + 1) := by
      change 2 * n * s.round.val + (n + s.count - 1) + 1 = 2 * n * (s.round.val + 1)
      rw [Nat.mul_succ]
      omega
    rw [afterShape, h, up_full_eq_next_down]
    simp only [clockShape, ha, Nat.mul_div_cancel_left _ (show 0 < 2 * n by omega),
      Nat.mul_mod_right, Nat.zero_le, ite_true]
  · let k : Fin (2 * n) := ⟨n + s.count, by omega⟩
    have ha : s.afterTime = roundTime s.round k := by
      apply Fin.ext
      change 2 * n * s.round.val + (n + s.count - 1) + 1 = 2 * n * s.round.val + (n + s.count)
      omega
    rw [ha, clock_shape_round (by omega)]
    change (if n + s.count ≤ n then downShape s.round.val (n + s.count)
      else upShape s.round.val (n + s.count - n)) = _
    rw [ite_eq_right (show ¬ n + s.count ≤ n by omega), Nat.add_sub_cancel_left]
    rfl

/-- Every actual upward slot uses the identity logical matrix. -/
theorem gate_before_time_identity {n R : ℕ} (s : ReturnStep n R) (C : ArrangedCircuit n R) :
    C.gateMatrixAt s.beforeTime.val = 1 := by
  have hk := s.beforeOffset.isLt
  have hp := s.countPos
  rw [ArrangedCircuit.gateMatrixAt, dite_eq_left s.before_time_lt]
  apply C.round_up_identity
  change n ≤ (2 * n * s.round.val + s.beforeOffset.val) % (2 * n)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  change n ≤ n + s.count - 1
  omega

/-- Adjacent source history coordinates along the return have the same logical circuit prefix. -/
theorem prefix_eq {n R : ℕ} (s : ReturnStep n R) (C : ArrangedCircuit n R) :
    C.prefixMatrix s.afterTime.val = C.prefixMatrix s.beforeTime.val := by
  change C.prefixMatrix (s.beforeTime.val + 1) = C.prefixMatrix s.beforeTime.val
  rw [ArrangedCircuit.prefixMatrix, s.gate_before_time_identity C, one_mul]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ReturnStep
