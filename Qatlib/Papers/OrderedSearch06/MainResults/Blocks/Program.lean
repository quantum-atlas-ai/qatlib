/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Blocks.Phase

@[expose] public section

/-!
# A clean-register implementation of a complete comparison word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Blocks

open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Matrix

variable {b n k : ℕ} [NeZero b]

/-- Lift fixed data gates. Expand each formal comparison into reversible
addressing, a single phase call and restoration of the block label. -/
def compile (n : ℕ) (f : Fin b → ℕ) : Circuit (Fin (2*b)) → Circuit (Register n b)
  | [] => []
  | Step.gate U :: c => Step.gate (TensorGate 1 U) :: compile n f c
  | Step.query :: c => Step.gate (permMatrix (attach f)) :: Step.query ::
      Step.gate (permMatrix (attach f)) :: Step.gate (sign n b) :: compile n f c

/-- The compiled comparison circuit returns the address register to
its empty state on every input vector. -/
theorem run (o : Fin n → Bool) (f : Fin b → ℕ) (c : Circuit (Fin (2*b)))
    (v : QState (Fin (2*b))) :
    Run (oracle b o) (compile n f c) (TensorState (Ket 0) v) =
      TensorState (Ket 0) (Run (comparisonPhase (NeZero.pos b)
        (fun i => paddedComparisons o (f i))) c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons s c ih =>
    cases s with
    | gate U =>
      rw [compile,run_gate,applyGate_tensorGate,applyGate_one,ih,run_gate]
    | query =>
      have he := one o f v
      dsimp only at he
      rw [compile,run_gate,run_query,run_gate,run_gate,he,ih,run_query]

/-- One comparison call is preserved at each step. The fixed register
overhead is two address swaps and a known sign per call. -/
theorem counts (n : ℕ) (f : Fin b → ℕ) (c : Circuit (Fin (2*b))) :
    QueryCount (compile n f c) = QueryCount c ∧
    GateCount (compile n f c) = GateCount c + 3*QueryCount c := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons s c ih =>
    cases s <;> simp [compile,ih] <;> omega

end Qatlib.Papers.OrderedSearch06.MainResults.Blocks
