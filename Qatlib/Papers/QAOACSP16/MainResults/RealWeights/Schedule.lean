/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Grid spacing, gain and shot schedules

For fixed arity, amplitude bound and normalized variance floor,
the grid has order √D points. Each ideal rounding error consumes
at most half the finite assignment guarantee.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Budget

open Grid Trial Estimate

variable {B v : ℝ} {k D m : ℕ}

/-- Second moment in the standard bounded preparation units. -/
def normalized (B v : ℝ) := v/(2*B)^2

/-- Coefficient supplied by the all-degrees result. -/
def strength (k : ℕ) (B v : ℝ) := Uniform.coefficient k (normalized B v)

/-- A positive number of cells at the inverse target accuracy. -/
def cells (k D : ℕ) (B v : ℝ) := ⌈2 * Real.sqrt D / strength k B v⌉₊ + 1

/-- Repeated preparations, aiming at a grid success probability 15/16. -/
def shots (k D : ℕ) (B v : ℝ) :=
  Trial.rounds k (Uniform.padded k D (normalized B v)) (normalized B v) 16

/-- Physical phase for the unscaled grid weights. -/
def angle (k D : ℕ) (B v : ℝ) :=
  phaseAngle (Uniform.padded k D (normalized B v))/(2*B)

/-- The assignment margin on the actual real input. -/
def margin (k D m : ℕ) (B v : ℝ) := B * strength k B v * m / Real.sqrt D

/-- Error budget on the space of the original inputs. -/
def loss (k D m : ℕ) (B v : ℝ) :=
  16 * (Uniform.loss k (normalized B v) * ((D:ℝ)^3/m))

/-- Positivity of the retained coefficient. -/
theorem strength_pos (k : ℕ) (hB : 0 < B) (hv : 0 < v) :
    0 < strength k B v :=
  Uniform.positive k _ (div_pos hv (by positivity))

/-- Grid size is always positive. -/
theorem cells_pos (k D : ℕ) (B v : ℝ) : 0 < cells k D B v := Nat.succ_pos _

/-- Repetition count is always positive. -/
theorem shots_pos (k D : ℕ) (B v : ℝ) : 0 < shots k D B v := rounds_pos _ _ _ _

/-- The number of repetitions scales with the square root of the degree. -/
theorem shots_eq (k D : ℕ) (B v : ℝ) :
    shots k D B v = ⌈Real.sqrt D * Real.log 16 / strength k B v⌉₊ + 1 :=
  Uniform.budget k D _ _

/-- The full worst-case error from rounding all m terms is no
larger than the margin reserved for the original objective. -/
theorem precision (k m : ℕ) (hD : 0 < D) (hB : 0 < B) (hv : 0 < v) :
    m * (2*B/(cells k D B v:ℝ)) ≤ margin k D m B v := by
  have hp := strength_pos k hB hv
  have hs : 2*Real.sqrt D / strength k B v ≤ cells k D B v :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hc : (0:ℝ) < cells k D B v := Nat.cast_pos.mpr (cells_pos _ _ _ _)
  have he := (div_le_iff₀ hp).mp hs
  unfold margin
  rw [← mul_div_assoc,div_le_div_iff₀ hc (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ B*m)]

/-- Exact relationship to the target in the finite-weight guarantee. -/
theorem finite_target (k D m : ℕ) (B v : ℝ) :
    2*B * (Uniform.coefficient k (normalized B v) / Real.sqrt D) * m =
      2 * margin k D m B v := by
  rw [margin,strength]
  ring

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Budget
