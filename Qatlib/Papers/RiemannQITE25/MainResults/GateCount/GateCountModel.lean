/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Tactic
public import Mathlib.Data.Rat.Defs

@[expose] public section

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

/-!
# RiemannQITE25 — DB-QITE gate-count ledger (model)

Source: arXiv:2504.01065v1 (1 Apr 2025), *Role of Riemannian geometry in
double-bracket quantum imaginary-time evolution* (Zander, Seidel, Xiaoyue,
Gluza).  Fixed Claim `c001`, paper §3.1, pp. 5–6 and footnote 3.

The source gives two totals for one all-zero phase in Equation (12).
A fresh flag receives a variable phase and is then uncomputed.
Footnote 3 charges `0.5 n` for the classically selected corrections.
This model allocates the remaining costs to `n - 2` intermediate ANDs
and one final flag. The measured final charge of two is a modeling
choice. The paper gives no gate list establishing that assignment.

The closed forms in `SourceGateCount` concern these assignments.
`ReferencePhase` proves the coherent count directly on a local circuit.
`MeasuredCost` computes an alternative mean from a concrete measurement
instrument. The Hamiltonian simulation in Equation (16) has a separate
ledger, even where its numerical total coincides with a reflection.
-/

namespace Qatlib.Papers.RiemannQITE25.MainResults.GateCount

/-- Control count of the `n`-qubit reflection `e^{i√s |0⟩⟨0|}`: the phase is
controlled on the remaining `n - 1` qubits (§3.1, p. 5). -/
def reflectionControlCount (n : ℕ) : ℕ := n - 1

/-- Length of the Gidney-AND compute ladder: combining `n - 1` control bits
into one ancilla needs `n - 2` binary ANDs (§3.1, p. 5, Gidney [8]). -/
def andLadderLength (n : ℕ) : ℕ := n - 2

/-- Entangling gates charged by the compute stage of one Gidney logical AND. -/
def andComputeCost : ℚ := 3

/-- Entangling gates charged by the explicit inverse (measurement-free)
uncompute stage of one Gidney logical AND. -/
def andUncomputeCost : ℚ := 3

/-- Expected charge of the measurement-based uncompute for the whole ladder.
Footnote 3 (p. 5) states that the classically-controlled `Z` is triggered
half of the times and adds `0.5 n` to the runtime. -/
def classicalCorrectionCount (n : ℕ) : ℚ := (n : ℚ) / 2

/-- Residual charge assigned to the final flag. The measured value is
inferred from the total and the footnote. No local implementation of
a two-CNOT AND is assumed. -/
def finalRungCost : Bool → ℚ
  | true => 2
  | false => 6

/-- Entangling cost of one non-final rung of the ladder: the Gidney-AND
compute, plus the explicit inverse when no mid-circuit measurement is allowed
(the measurement-based uncompute is charged separately in
`classicalCorrectionCount`). -/
def rungCost : Bool → ℚ
  | true => andComputeCost
  | false => andComputeCost + andUncomputeCost

/-- Conditional ledger for one reference phase. The measured mode
charges the correction cost separately from the flag computation. -/
def dbqiteEntanglingCount (n : ℕ) (midCircuit : Bool) : ℚ :=
  (andLadderLength n : ℚ) * rungCost midCircuit + finalRungCost midCircuit +
    (if midCircuit then classicalCorrectionCount n else 0)

/-- The ledger charges one variable-angle phase on the computed flag. -/
def dbqitePhaseGateCount (_n : ℕ) : ℕ := 1

/-- Entangling gates in one two-local Trotter term: two CNOTs (§3.1, p. 4). -/
def twoLocalTermEntanglingCount : ℕ := 2

/-- Bonds of the 1-D Heisenberg chain of Eq. (16) on `n` qubits. -/
def heisenbergBondCount (n : ℕ) : ℕ := n - 1

/-- Two-local Pauli-pair terms of Eq. (16): `XX`, `YY`, `ZZ` on every bond. -/
def heisenbergTermCount (n : ℕ) : ℕ := 3 * heisenbergBondCount n

/-- Entangling gates of one measurement-free Hamiltonian-simulation layer:
every two-local term is two CNOTs. -/
def heisenbergTrotterEntangling (n : ℕ) : ℕ :=
  heisenbergTermCount n * twoLocalTermEntanglingCount

end Qatlib.Papers.RiemannQITE25.MainResults.GateCount
