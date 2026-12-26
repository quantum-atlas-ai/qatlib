/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.AdjointInstructions
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.QSVT

@[expose] public section

/-!
# Oracle instruction words and QSVT compilation

This compiler uses fixed matrix gates and separate forward and adjoint oracle slots.
Matrix evaluation and the two counters make the cost of singular value transformation explicit
[GilyenSuLowWiebe2019].

The compiler `compileQSVT` realizes the phased alternating sequence. Exchanging query directions
corresponds to replacing the oracle by its adjoint and preserves both instruction counts.

## Main statements

* `evaluate_compileQSVT`: compilation evaluates to `phasedAlternating`.
* `queryCount_compileQSVT`: one oracle query is used per phase-list entry.
* `gateCount_compileQSVT`: the fixed-gate count is the phase-list length plus one.

## References

* [Gilyén et al., 2019][GilyenSuLowWiebe2019]
-/

open Qatlib.Concepts.PhaseGeometry.Phase

namespace Qatlib.Concepts.CoherentSim.CoherentOAA

open Matrix

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The recursive oracle word implementing the phased alternating sequence, with query
directions exchanged in each recursive tail. -/
noncomputable def compileQSVT (P Q : Matrix H H ℂ) (base : ℂ) :
    List ℂ → List (AdjointStep H)
  | [] => [.gate (phaseRotation Q base)]
  | z :: zs => .gate (phaseRotation Q z) :: .forward ::
      (compileQSVT Q P base zs).map swapQueries

/-- The compiled QSVT word evaluates exactly to the phased alternating matrix sequence. -/
theorem evaluate_compileQSVT (U P Q : Matrix H H ℂ) (base : ℂ) (zs : List ℂ) :
    evaluate U (compileQSVT P Q base zs) = phasedAlternating U P Q base zs := by
  induction zs generalizing U P Q with
  | nil => simp [compileQSVT, evaluate, instructionMatrix, phasedAlternating]
  | cons z zs ih =>
    simp [compileQSVT, evaluate, instructionMatrix, evaluate_swapQueries, ih,
      phasedAlternating, Matrix.mul_assoc]

omit [Fintype H] in

/-- The compiled QSVT word has one oracle query per phase-list entry. -/
theorem queryCount_compileQSVT (P Q : Matrix H H ℂ) (base : ℂ) (zs : List ℂ) :
    adjointQueryCount (compileQSVT P Q base zs) = zs.length := by
  induction zs generalizing P Q with
  | nil => rfl
  | cons z zs ih => simp [compileQSVT, adjointQueryCount, ih]

omit [Fintype H] in

/-- The compiled QSVT word has one more fixed gate than the number of phase-list entries. -/
theorem gateCount_compileQSVT (P Q : Matrix H H ℂ) (base : ℂ) (zs : List ℂ) :
    adjointGateCount (compileQSVT P Q base zs) = zs.length + 1 := by
  induction zs generalizing P Q with
  | nil => rfl
  | cons z zs ih => simp [compileQSVT, adjointGateCount, ih]

end Qatlib.Concepts.CoherentSim.CoherentOAA
