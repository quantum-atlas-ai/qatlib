/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TableScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integer numerators of the two-sided return bounds

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Common factor used to clear the fractional correction in returnLower. -/
def tailScale (d : ℕ) := 4*(d-2)

/-- Numerator added back when separating the negative contribution of
the current return count from the second difference. -/
def currentCount (d w k : ℕ) :=
  (d-1)*(d-2)*(2*k+1)*(w*(k+1)+1)*returnDigit k d k

/-- All the positive terms of the error estimate after multiplying by 4(d−2).
Subtraction is deferred until the real comparison. -/
def correctionCount (d w k : ℕ) :=
  (d-1)*((d-2)*((2*k+1)*(w*(k+1)+1)*precedingCount d k +
    (2+w*(4*k+5))*returnDigit k d k) + 4*w*(2*k+1)*returnDigit k d k)

/-- Clearing the correction uses two natural numbers and preserves the
full precision of the two-probability estimate. -/
theorem correctionCount_eq (hd : 2 < d) (w : ℕ) {k : ℕ} (hk : 0 < k) :
    (correctionCount d w k : ℝ) - (currentCount d w k : ℝ) =
      (tailScale d : ℝ) * stepDenominator d k *
        (((d:ℝ)-1)/4 * returnCorrection d w k) := by
  have : NeZero d := ⟨by omega⟩
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  have hh : (d:ℝ)-2 ≠ 0 := (sub_pos.mpr hd').ne'
  unfold correctionCount currentCount tailScale
  push_cast [Nat.cast_sub hd.le,Nat.cast_sub (show 1 ≤ d by omega)]
  rw [precedingCount_eq hk,finalCount_eq,returnCorrection]
  field_simp
  ring

/-- Common denominator for the angular integral of order p. -/
def tableDenominator (d w p k : ℕ) :=
  tailScale d * stepDenominator d k * (d-(w+2)) * (2*d)^p

/-- Scaled upper numerator for either integral. -/
def tableCeiling (d w k : ℕ) := tailScale d * upperCount d w k

/-- The denominator of the table bound is strictly positive throughout the
convergence region. -/
theorem tableDenominator_pos {w : ℕ} (hd : w+2 < d) (p k : ℕ) :
    0 < tableDenominator d w p k := by
  have : NeZero d := ⟨by omega⟩
  have hz : 0 < d := by omega
  have hd' := Nat.sub_pos_of_lt hd
  have hx : 0 < d-2 := by omega
  have hn := stepDenominator_pos d k
  unfold tableDenominator tailScale
  positivity

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
