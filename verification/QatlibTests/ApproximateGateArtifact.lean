/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.GateArtifacts.Ledger.Approximation
import Qatlib.Concepts.GateArtifacts.Ledger.ParallelDepth
import Mathlib.Tactic.NormNum

/-!
# Consumer checks for approximate located compilation

The first gate emits two occurrences on one wire. The other emits one
occurrence on a disjoint wire and has zero local error. The resulting
artifact has three gates, admits two layers and attains depth two.
-/

namespace QatlibTests.ApproximateGateArtifact

open Qatlib.Concepts.GateArtifacts
open Qatlib.Concepts.GateArtifacts.Ledger
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Matrix.Norms.L2Operator

/-- A gate using only the first wire. -/
private def leftGate : LocatedGate Bool := ⟨{false}, some 1, some 0, some 0⟩

/-- A gate using only the second wire. -/
private def rightGate : LocatedGate Bool := ⟨{true}, some 1, some 0, some 0⟩

/-- The two input gates in execution order. -/
private def source : Artifact Bool := [leftGate, rightGate]

/-- Replace the first gate by two occurrences and keep the second gate. -/
private def replace (g : LocatedGate Bool) : Replacement Bool :=
  if false ∈ g.wires then ⟨[g, g], 2⟩ else ⟨[g], 0⟩

/-- The first ideal gate has a sign that is absent in the actual implementation. -/
private noncomputable def ideal (g : LocatedGate Bool) : Matrix (Fin 1) (Fin 1) ℂ :=
  if false ∈ g.wires then -1 else 1

/-- Every emitted gate will be interpreted as the identity. -/
private def actual (_g : LocatedGate Bool) : Matrix (Fin 1) (Fin 1) ℂ := 1

/-- Both source blocks satisfy their norm and error bounds. -/
private theorem certificate : ApproximationCertificate ideal actual replace source := by
  have hmem : ∀ g ∈ source, g = leftGate ∨ g = rightGate := by
    intro g hg
    simpa [source] using hg
  constructor
  · intro g hg
    rcases hmem g hg with rfl | rfl <;> simp [ideal, leftGate, rightGate]
  · intro g hg
    rcases hmem g hg with rfl | rfl <;>
      simp [executionOperator, actual, replace, leftGate, rightGate]
  · intro g hg
    rcases hmem g hg with rfl | rfl
    · have hnorm := norm_sub_le (-1 : Matrix (Fin 1) (Fin 1) ℂ) 1
      have hrhs : ‖(-1 : Matrix (Fin 1) (Fin 1) ℂ)‖ + ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 2 := by
        norm_num
      rw [hrhs] at hnorm
      simpa [ideal, replace, executionOperator, actual, leftGate] using hnorm
    · simp [ideal, replace, executionOperator, actual, rightGate]

example :
    ‖executionOperator ideal source - executionOperator actual (compiledArtifact replace source)‖ ≤ 2 := by
  simpa [compilationError, replace, source, leftGate, rightGate] using compilation_error_le certificate

example :
    ‖executionOperator ideal (source ++ source) -
      executionOperator actual (compiledArtifact replace (source ++ source))‖ ≤ 4 := by
  have h := compilation_error_le (certificate.append certificate)
  rw [compilation_error_append] at h
  norm_num [compilationError, replace, source, leftGate, rightGate] at h
  exact h

example : (compiledArtifact replace source).length = 3 := by decide

example : depth (compiledArtifact replace source) ≤ 2 := by
  have h : ∀ layer ∈ ([[leftGate], [leftGate, rightGate]] : List (Artifact Bool)),
      IsParallelLayer layer := by
    intro layer hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp [IsParallelLayer]
    · simp [IsParallelLayer, leftGate, rightGate]
  exact depth_flatten_le_layer_count [[leftGate], [leftGate, rightGate]] h

example : depth (compiledArtifact replace source) = 2 := by
  change depth ([leftGate, leftGate] ++ [rightGate]) = 2
  rw [depth_append_eq_max_of_disjoint _ _ (by decide)]
  change max (depth (List.replicate 2 leftGate)) (depth (List.replicate 1 rightGate)) = 2
  rw [depth_replicate_of_nonempty _ (by decide), depth_replicate_of_nonempty _ (by decide)]
  decide

example {R : Type*} [Fintype R] [DecidableEq R] (realize : LocatedGate Bool → Matrix R R ℂ)
    (oracle : Matrix R R ℂ) (ψ : QState R) :
    Run oracle (toCircuit R realize [leftGate, rightGate]) ψ =
      ApplyGate (realize rightGate * realize leftGate) ψ := by
  simpa [executionOperator] using run_to_circuit_eq_execution realize [leftGate, rightGate] oracle ψ

end QatlibTests.ApproximateGateArtifact
