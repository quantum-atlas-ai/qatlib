/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GrpJuntaTest15.MainResults.BooleanAdversary
import all Qatlib.Papers.GrpJuntaTest15.MainResults.BooleanAdversary
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Classical Matrix.Norms.L2Operator ENNReal
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Papers.GrpJuntaTest15.MainResults

example (n : ℕ) (X W : Type)
    [Fintype X] [DecidableEq X] [Fintype W]
    (bits : X → Fin n → Fin 2) (yes : X → Bool) (Γ : Matrix X X ℂ)
    (C : Circuit ((Fin n × Fin 2) × W)) (ψ : QState ((Fin n × Fin 2) × W))
    (out : Bool → Matrix ((Fin n × Fin 2) × W) ((Fin n × Fin 2) × W) ℂ)
    (hΓ : Γ.IsHermitian) (hz : ∀ x y, yes x = yes y → Γ x y = 0)
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ) (hout : IsPovm out)
    (hsolve : ∀ x, (2 : ℝ) / 3 ≤
      povmProb out (yes x) (Run (booleanResponseOracle (bits x)) C ψ)) :
    (1 - 2 * Real.sqrt ((1 / 3) * (1 - 1 / 3))) * ‖Γ‖ ≤
      2 * (QueryCount C) * maxFilterNorm bits Γ ∧
    ENNReal.ofReal ((1 - 2 * Real.sqrt ((1 / 3) * (1 - 1 / 3))) / 2) *
      advPmValue bits yes ≤ ((QueryCount C : ℕ) : ℝ≥0∞) :=
  Qatlib.Papers.GrpJuntaTest15.MainResults.boolean_block_query_lower_bound n X W bits yes Γ C ψ out hΓ hz hC hψ hout hsolve

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.GrpJuntaTest15.MainResults.boolean_block_query_lower_bound
    ``Qatlib.Papers.NegWeights06.MainResults.QueryLowerBound.theorem2_boolean
