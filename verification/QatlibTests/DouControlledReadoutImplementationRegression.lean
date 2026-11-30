/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GramQueryCore.GramRealization.ControlledReadout
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Controlled Collision Readout Implementation Regression

A theorem and examples verify the compressed collision readout on a three-label family where two labels collide: full and compressed readouts have equal outcome marginals, the output stays normalized for unitary interleaving, the query word carries exactly one adjoint query and gate, and its evaluation reproduces the readout output.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
namespace QatlibTests.DouControlledReadoutImplementationRegression
open Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout
noncomputable section

private def full : Fin 3 → Equiv.Perm (Fin 3) := fun i =>
  if i=1 then Equiv.swap 0 1 else Equiv.refl _
private def compressed : Fin 3 → Equiv.Perm Bool := fun i =>
  if i=1 then Equiv.swap false true else Equiv.refl _

-- Labels 0 and 2 collide while label 1 differs; the compressed dimension goes from 3 to 2 — by no means a coordinate-by-coordinate copy.
/-- The exact `collisions` invariant under the original hypotheses and resource conventions. -/
private theorem collisions (i j : Fin 3) :
    full i 0 = full j 0 ↔ compressed i false = compressed j false := by
  fin_cases i <;> fin_cases j <;> norm_num [full, compressed]

example (U : Matrix (Fin 3) (Fin 3) ℂ) (a : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (x : Fin 3) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.output U full a 0) (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1=x)) =
      Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.output U compressed a false) (Finset.univ.filter (fun p : Fin 3 × Bool => p.1=x)) :=
  Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.output_marginal_eq U full compressed a 0 false collisions x

example (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (a : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (ha : Qatlib.Foundations.PureStateMath.Normalized a) : Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.output U compressed a false) :=
  Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.output_normalized U compressed a false hU ha

example (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.queryWord (J := Bool) U) = 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.queryWord (J := Bool) U) = 1 := Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.queryWord_counts U

example (U : Matrix (Fin 3) (Fin 3) ℂ) (a : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    Qatlib.Foundations.PureStateMath.ApplyGate (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.selector compressed) (Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.queryWord U))
      (Qatlib.Foundations.PureStateMath.TensorState a (Qatlib.Foundations.PureStateMath.Ket false)) = Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.output U compressed a false :=
  Qatlib.Concepts.GramQueryCore.GramRealization.ControlledCollisionReadout.queryWord_correct U compressed a false

end
end QatlibTests.DouControlledReadoutImplementationRegression
