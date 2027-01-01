/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Blocks.Program

@[expose] public section

/-!
# Unitarity and all acceptance events for the addressed ordered-search comparison
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Blocks

open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Matrix

variable {b n k : ℕ} [NeZero b]

/-- Every supplied data unitary is legal on the enlarged space, as are
the reversible address swaps and the known diagonal operation. -/
theorem valid (n : ℕ) (f : Fin b → ℕ) (c : Circuit (Fin (2*b))) (hc : IsUnitaryCircuit c) :
    IsUnitaryCircuit (compile n f c) := by
  induction c with
  | nil => exact isUnitaryCircuit_nil
  | cons s c ih =>
    cases s with
    | gate U =>
      rw [isUnitaryCircuit_gate] at hc
      exact (isUnitaryCircuit_gate _ _).mpr
        ⟨tensorGate_unitary (Submonoid.one_mem _) hc.1,ih hc.2⟩
    | query =>
      rw [isUnitaryCircuit_query] at hc
      simp [compile,unitary,sign_legal,ih hc]

/-- The added address can be ignored by every final data measurement. -/
theorem readout (o : Fin n → Bool) (f : Fin b → ℕ) (c : Circuit (Fin (2*b)))
    (v : QState (Fin (2*b))) (S : Finset (Fin (2*b))) :
    MeasureProb (Run (oracle b o) (compile n f c) (TensorState (Ket 0) v))
      (Finset.univ ×ˢ S) =
    MeasureProb (Run (comparisonPhase (NeZero.pos b)
      (fun i => paddedComparisons o (f i))) c v) S := by
  rw [run,measureProb_tensorState_right (normalized_ket _)]

end Qatlib.Papers.OrderedSearch06.MainResults.Blocks
