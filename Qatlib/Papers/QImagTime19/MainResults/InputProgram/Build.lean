/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.InputCost.Growth
public import Qatlib.Papers.QImagTime19.MainResults.TaylorObjective.Trajectory

@[expose] public section

/-!
# Generate one- and two-qubit gate lists directly from local coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.InputProgram

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Filters filterTable embedded tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.ClusterProgram (controller supported)
open Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth (exponent slope)
open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level)
open Qatlib.Papers.QImagTime19.MainResults.JacobiSolver (localSolve charge)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (sites curve)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
  (nativeSteps nativeTotalWork gateBound compile_native_sequence)
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

variable {N d m n k q r l w : ℕ} [NeZero m] {F : Fin m → Finset (Fin N)}
  {p : Fin N ↪ (Fin d → ℤ)} {A K : Filters F} {a : Fin N → State Bool}
  {τ β C v ε : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.Resource.Givens (compileSites decompose placeWord)
open Qatlib.Papers.QImagTime19.MainResults.Resource.SiteOrder (compact)

/-- The unitary applied to the local site labels is compiled using the
same coordinates used for its calculation. The full-register matrix is
absent from the numerical evaluation. -/
def emit (i : Fin N) (T : Finset (Fin N)) (q k r l : ℕ) (a : Fin N → State Bool)
    (K : Filters F) (t : ℕ) : Run (List (ReflectionGate N)) :=
  (ClusterProgram.pulse localSolve T q k r l a K t).bind fun U =>
    (decompose (relabelGate (compact T) U.val)).bind (placeWord i T)

/-- One polynomial table is shared across the entire pulse list.
A prefix j uses exactly j solves and j native compilation steps. -/
def build (i : Fin N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q k r l : ℕ)
    (a : Fin N → State Bool) (A : Filters F) (τ : ℝ) (j : ℕ) : Run (List (ReflectionGate N)) :=
  (FilterTaylor.table A τ (TaylorData.bits q k r l)).bind fun K =>
    let f := fun t => emit i (gates p F v t) q k r l a K t
    ⟨schedule (fun t => (f t).value) j,∑ t ∈ Finset.range j, (f t).work⟩

theorem emit_eq (i : Fin N) (T : Finset (Fin N)) (q k r l : ℕ) (a : Fin N → State Bool)
    (K : Filters F) (t : ℕ) :
    let y := ClusterProgram.pulse localSolve T q k r l a K t
    emit i T q k r l a K t =
      y.bind fun U => compileSites i T (lift (splitSites T) U.val) := by
  simp only [emit,Resource.Givens.compileSites_lift]

theorem build_value (i : Fin N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q k r l : ℕ)
    (a : Fin N → State Bool) (A : Filters F) (τ : ℝ) (j : ℕ) :
    let K := (FilterTaylor.table A τ (TaylorData.bits q k r l)).value
    let U := controller localSolve p v q k r l a K
    (build i p v q k r l a A τ j).value = schedule (nativeSteps i (gates p F v) U) j := by
  simp only [build,Run.bind,emit_eq]
  rfl

theorem build_work (i : Fin N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q k r l : ℕ)
    (a : Fin N → State Bool) (A : Filters F) (τ : ℝ) (j : ℕ) :
    let z := FilterTaylor.table A τ (TaylorData.bits q k r l)
    let U := controller localSolve p v q k r l a z.value
    (build i p v q k r l a A τ j).work =
      z.work + (ClusterProgram.work localSolve p v q k r l a z.value j +
        nativeTotalWork i (gates p F v) U j) := by
  simp only [build,Run.bind,emit_eq,Finset.sum_add_distrib]
  rfl

end Qatlib.Papers.QImagTime19.MainResults.InputProgram
