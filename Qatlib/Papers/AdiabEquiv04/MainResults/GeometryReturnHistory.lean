/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnCompression
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnTime
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryHistoryBasis

@[expose] public section

/-!
# Upward propagation in the time and data coordinates

The compressed upward term of arXiv:quant-ph/0405098v2, Claim 4.4,
is the adjacent-time propagation matrix with identity on the logical
register. This includes the diagonal terms at the start and end of
the return sweep, and the final time of the arranged circuit.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ReturnStep

/-- The physical upward operator compresses to the identity-gate history term in absolute time. -/
theorem history_compression {n R : ℕ} (s : ReturnStep n R) :
    let embed := fun a : Fin (clockLength n R + 1) × CompBasis n =>
      (legalWordEquiv (show 0 < n from Nat.lt_of_lt_of_le (by decide : 0 < 2) s.height)).toFun a |>.val
    s.propagation.mat.submatrix embed embed = fun a b =>
      (if (a.1 = b.1 ∧ a.2 = b.2) ∧ a.1 = s.beforeTime then 1 else 0) +
      (if (a.1 = b.1 ∧ a.2 = b.2) ∧ a.1 = s.afterTime then 1 else 0) -
      (if (a.1 = s.afterTime ∧ b.1 = s.beforeTime) ∧ a.2 = b.2 then 1 else 0) -
      (if (b.1 = s.afterTime ∧ a.1 = s.beforeTime) ∧ b.2 = a.2 then 1 else 0) := by
  classical
  intro embed
  funext a b
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) s.height
  change s.propagation.mat (placeBits (clockShape a.1) a.2) (placeBits (clockShape b.1) b.2) = _
  rw [s.legal_entry _ _ (clock_shape_legal hn a.1) (clock_shape_legal hn b.1)]
  have htime (t u : Fin (clockLength n R + 1)) : clockShape t = clockShape u ↔ t = u :=
    (clock_shape_injective (R := R) hn).eq_iff
  simp only [clockEntry, ← s.before_time_shape, ← s.after_time_shape, htime]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ReturnStep
