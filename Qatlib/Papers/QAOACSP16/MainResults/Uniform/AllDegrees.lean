/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single choice of scale for all positive degree bounds

For a fixed arity and a fixed variance floor, replace the degree
upper bound D by N times D. The integer N is independent of D,
the instance size and the hypergraph. This handles small D as well
as the large-degree asymptotic regime.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Uniform

open Selection Estimate Trial

/-- A multiplier large enough for the signal to dominate the
quadratic error already at D = 1. -/
def multiplier (k : ℕ) (v : ℝ) := ⌈(slack k / rate k v)^2⌉₊ + 1

/-- Degree parameter used in the phase and shot schedules. -/
def padded (k D : ℕ) (v : ℝ) := multiplier k v * D

/-- Gain coefficient for the assignment, independent of D and m. -/
def coefficient (k : ℕ) (v : ℝ) := rate k v / (4 * Real.sqrt (multiplier k v))

/-- Constant in the instance tail estimate, also independent of D and m. -/
def loss (k : ℕ) (v : ℝ) := 32 * (k:ℝ)^2 * (multiplier k v : ℝ)^3 / rate k v^2

variable (k D : ℕ) (v : ℝ)

/-- Padding respects the input bound. -/
theorem ge : D ≤ padded k D v := Nat.le_mul_of_pos_left D (Nat.succ_pos _)

/-- The degree-independent coefficient is positive. -/
theorem positive (hv : 0 < v) : 0 < coefficient k v := by
  have hp : 0 < multiplier k v := Nat.succ_pos _
  exact div_pos (rate_pos _ hv) (by positivity)

/-- Uniform signal condition for every positive degree. -/
theorem large (hD : 0 < D) (hv : 0 < v) :
    0 < padded k D v ∧ slack k ≤ rate k v * Real.sqrt (padded k D v) := by
  refine ⟨hD.trans_le (ge k D v),?_⟩
  rw [← div_le_iff₀' (rate_pos k hv)]
  apply Real.le_sqrt_of_sq_le
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hD)

/-- The exact gain retains the reciprocal square-root dependence. -/
theorem margin :
    gap k (padded k D v) v = coefficient k v / Real.sqrt D := by
  rw [gap,coefficient,padded,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- The instance error retains the cubic dependence on D. -/
theorem error (m : ℕ) :
    (32*(k:ℝ)^2 / rate k v ^ 2)*((padded k D v:ℝ)^3/m) =
      loss k v * ((D:ℝ)^3/m) := by
  rw [padded,loss,Nat.cast_mul]
  ring

/-- Square-root shot count for the padded phase scale. -/
theorem budget (s : ℝ) :
    rounds k (padded k D v) v s = ⌈Real.sqrt D * Real.log s / coefficient k v⌉₊ + 1 := by
  rw [rounds,margin,div_div_eq_mul_div]
  ring_nf

end Qatlib.Papers.QAOACSP16.MainResults.Uniform
