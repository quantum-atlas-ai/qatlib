/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Reported counts for one reference phase

In arXiv:2504.01065v1, Section 3.1 (pp. 5–6), the counts concern the
all-zero phase subroutine of Equation (12). The Hamiltonian simulations
and recursive preparation calls have separate costs.

The original statement predicate is retained for compatibility.
Only the phase count depends on its input. See `ReferencePhase` for
a coherent implementation, `MeasuredCost` for the expectation in one
explicit measured implementation, and `Word` for the recursive calls.
-/

set_option autoImplicit false

namespace Qatlib.Papers.RiemannQITE25.MainResults.GateCount

/-- Reported mean entangling count for a measured reference phase. -/
def dbqiteEntanglingWith (n : ℕ) : ℚ := 7 / 2 * (n : ℚ) - 4

/-- Reported entangling count for a coherent reference phase. -/
def dbqiteEntanglingWithout (n : ℕ) : ℚ := 6 * (n : ℚ) - 6

/-- Number of variable-angle phase gates reported for one reference pulse. -/
def dbqitePhaseGates (_n : ℕ) : ℕ := 1

/-- Subtracting the expected correction cost stated in footnote 3 leaves
the constant part of the reported measured ledger. -/
theorem footnote_decomposition (n : ℕ) :
    dbqiteEntanglingWith n = (3 * (n : ℚ) - 4) + 1 / 2 * (n : ℚ) := by
  unfold dbqiteEntanglingWith
  linarith

/-- Legacy predicate. The two entangling equalities unfold by definition.
Its only check on the supplied function is `compile 0 n = 1`. -/
def dbqite_entangling_and_phase_gate_counts_statement (compile : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  2 ≤ n ∧ compile 0 n = 1 ∧
    (7 : ℚ) / 2 * (n : ℚ) - 4 = dbqiteEntanglingWith n
      ∧ 6 * (n : ℚ) - 6 = dbqiteEntanglingWithout n

/-- The legacy predicate gives no constraint on entangling gates. -/
theorem legacy_count_iff (compile : ℕ → ℕ → ℕ) (n : ℕ) :
    dbqite_entangling_and_phase_gate_counts_statement compile n ↔ 2 ≤ n ∧ compile 0 n = 1 :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, rfl⟩⟩

end Qatlib.Papers.RiemannQITE25.MainResults.GateCount
