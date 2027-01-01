/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.GateCount.GateCountModel
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.RingNF

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# RiemannQITE25 — compiled DB-QITE gate counts

Source: arXiv:2504.01065v1 (1 Apr 2025), *Role of Riemannian geometry in
double-bracket quantum imaginary-time evolution* (Zander, Seidel, Xiaoyue,
Gluza).  Fixed Claim `c001` (paper §3.1, pp. 5–6, footnote 3):

> The overall procedure has a favorable scaling valid in both the short and
> the long term: The procedure requires `3.5 n − 4` entangling gates [...] and
> only a single phase gate is executed [...]. When compiled without mid-circuit
> measurements, as done in the experiments, the procedure still has a favorable
> scaling of `6 n − 6` entangling gates.

The compiled object is the reflection `e^{i√s |0⟩⟨0|}` of Eq. (12): a phase
gate controlled on the remaining `n - 1` qubits, compiled by computing the
control status into a fresh ancilla with Gidney's logical AND, applying the
single phase gate there, and uncomputing the ancilla (§3.1, p. 5).  The paper's
two totals differ exactly in whether that uncomputation is measurement based
(footnote 3 charges its classically-controlled `Z` as `0.5 n` in expectation)
or fully coherent.

The theorems below are arithmetic consequences of `GateCountModel`.
In particular the measured final charge is inferred from the printed
total. The measured implementation in `MeasuredCost` instead computes
its mean from the Born distribution and its actual feedback lists.
-/

set_option autoImplicit false

namespace Qatlib.Papers.RiemannQITE25.MainResults.GateCount

/-- The reconstructed measured ledger has the mean printed in Section 3.1. -/
theorem dbqite_entangling_count_midCircuit (n : ℕ) (hn : 2 ≤ n) :
    dbqiteEntanglingCount n true = 3.5 * (n : ℚ) - 4 := by
  unfold dbqiteEntanglingCount andLadderLength rungCost andComputeCost
    finalRungCost classicalCorrectionCount
  have h : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub hn
  rw [h]
  norm_num
  ring

/-- The coherent ledger charges three gates to each AND and its inverse. -/
theorem dbqite_entangling_count_noMidCircuit (n : ℕ) (hn : 2 ≤ n) :
    dbqiteEntanglingCount n false = 6 * (n : ℚ) - 6 := by
  unfold dbqiteEntanglingCount andLadderLength rungCost andComputeCost
    andUncomputeCost finalRungCost
  have h : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub hn
  rw [h]
  norm_num
  ring

/-- The ledger includes one variable-angle phase. -/
theorem dbqite_single_phase_gate (n : ℕ) : dbqitePhaseGateCount n = 1 := rfl

/-- Both reference-phase ledgers are affine in the register size. -/
theorem dbqite_entangling_affine (midCircuit : Bool) :
    ∃ a b : ℚ, ∀ n : ℕ, 2 ≤ n →
      dbqiteEntanglingCount n midCircuit = a * (n : ℚ) + b := by
  cases midCircuit
  · exact ⟨6, -6, fun n hn => by
      rw [dbqite_entangling_count_noMidCircuit n hn]
      ring⟩
  · exact ⟨7 / 2, -4, fun n hn => by
      rw [dbqite_entangling_count_midCircuit n hn]
      ring⟩

/-- The measured ledger never exceeds the coherent one on its domain. -/
theorem dbqite_midCircuit_le_noMidCircuit (n : ℕ) (hn : 2 ≤ n) :
    dbqiteEntanglingCount n true ≤ dbqiteEntanglingCount n false := by
  rw [dbqite_entangling_count_midCircuit n hn,
    dbqite_entangling_count_noMidCircuit n hn]
  have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  linarith

/-- One separate simulation layer charges two CNOTs for each of the
three two-body Pauli terms on each open-chain bond in Equation (16). -/
theorem heisenberg_trotter_entangling_count (n : ℕ) (hn : 1 ≤ n) :
    heisenbergTrotterEntangling n = 6 * n - 6 := by
  unfold heisenbergTrotterEntangling heisenbergTermCount heisenbergBondCount
    twoLocalTermEntanglingCount
  omega

/-- The reflection and Hamiltonian ledgers give the same numerical
total for these choices. Their contributions must be counted separately. -/
theorem dbqite_noMidCircuit_eq_heisenberg (n : ℕ) (hn : 2 ≤ n) :
    dbqiteEntanglingCount n false = (heisenbergTrotterEntangling n : ℚ) := by
  rw [dbqite_entangling_count_noMidCircuit n hn,
    heisenberg_trotter_entangling_count n (by omega)]
  have h6 : ((6 * n - 6 : ℕ) : ℚ) = 6 * (n : ℚ) - 6 := by
    rw [Nat.cast_sub (by omega : 6 ≤ 6 * n)]
    push_cast
    ring
  rw [h6]

end Qatlib.Papers.RiemannQITE25.MainResults.GateCount
