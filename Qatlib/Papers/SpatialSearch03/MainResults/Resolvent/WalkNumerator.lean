/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WalkDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common integer denominator for finite return sums

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The numerator through r terms, for the first or second series depending
on the linear weight factor w. Every summand uses the same radix bound m. -/
def returnNumerator (m d w r : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0
    (fun k a => a*(2*d)^2 + (w*k+1)*returnDigit m d k) r

/-- At r = k+1 the common denominator is (2d)^(2k). -/
theorem returnNumerator_eq (d w : ℕ) [NeZero d] {m k : ℕ} (hk : k ≤ m) :
    (returnNumerator m d w (k+1) : ℝ) / (2*(d:ℝ))^(2*k) =
      ∑ j ∈ range (k+1), ((w:ℝ)*j+1) * returnMoment d j := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  induction k with
  | zero =>
    change ((0*(2*d)^2 + (w*0+1)*returnDigit m d 0 : ℕ) : ℝ) / _ = _
    simp [returnDigit_eq d hk,returnMoment_exact]
  | succ k ih =>
    change ((returnNumerator m d w (k+1) * (2*d)^2 +
        (w*(k+1)+1)*returnDigit m d (k+1) : ℕ) : ℝ) / _ = _
    rw [sum_range_succ _ (k+1),← ih (by omega),returnDigit_eq d hk,returnMoment_exact,
      show 2*(k+1)=2*k+2 by omega,pow_add]
    push_cast
    field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
