/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WalkNumerator
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Clearing the return probabilities and finite sums to integers

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Common step denominator for all terms in a truncated series. -/
def stepDenominator (d k : ℕ) := (2*d)^(2*k)

/-- Integer for the preceding return probability with the same denominator
as the most recent one. -/
def precedingCount (d k : ℕ) := returnDigit k d (k-1)*(2*d)^2

/-- Numerator of the upper bound before clearing the variance correction. -/
def upperCount (d w k : ℕ) :=
  (d-(w+2))*returnNumerator k d w (k+1) + (2*k+w+1)*(w*k+1)*returnDigit k d k

variable [NeZero d]

/-- Regular denominator for positive dimension. -/
theorem stepDenominator_pos (d k : ℕ) [NeZero d] : 0 < stepDenominator d k :=
  pow_pos (Nat.mul_pos (by decide) (NeZero.pos d)) _

/-- After clearing denominators the final return probability is a digit
of the generating-function computation. -/
theorem finalCount_eq (d k : ℕ) [NeZero d] :
    (returnDigit k d k : ℝ) = stepDenominator d k * returnMoment d k := by
  have hv : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [returnDigit_eq _ le_rfl,returnMoment_exact,stepDenominator]
  push_cast
  field_simp

/-- The preceding count is rescaled by one extra pair of steps. -/
theorem precedingCount_eq {k : ℕ} (hk : 0 < k) :
    (precedingCount d k : ℝ) = stepDenominator d k * returnMoment d (k-1) := by
  have hv : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [precedingCount,Nat.succ_sub_one,returnDigit_eq _ (Nat.le_succ _),stepDenominator,
    returnMoment_exact,show 2*(j+1)=2*j+2 by omega]
  push_cast
  rw [pow_add]
  field_simp

/-- The same denominator also clears the entire series through index k. -/
theorem returnSum_eq (d w k : ℕ) [NeZero d] :
    (returnNumerator k d w (k+1) : ℝ) =
      stepDenominator d k * (∑ j ∈ range (k+1), weightedReturn d w j) := by
  have hv : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have he := returnNumerator_eq d w (m:=k) (k:=k) le_rfl
  rw [stepDenominator]
  push_cast
  unfold weightedReturn
  rw [← he,mul_div_cancel₀ _ (by positivity)]

/-- Exact rescaling of the upper enclosure as a natural number. -/
theorem upperCount_eq {w : ℕ} (hd : w+2 < d) (k : ℕ) :
    (upperCount d w k : ℝ) = stepDenominator d k * returnUpper d w k := by
  rw [upperCount,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd.le,returnSum_eq,Nat.cast_mul,
    finalCount_eq,returnUpper,dimensionGap]
  push_cast
  simp only [weightedReturn]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
