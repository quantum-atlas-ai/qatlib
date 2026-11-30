/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.SzegedyDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import QatlibTests.PaidSzegedyWalkCoreRegression
public import QatlibTests.SourceDetectionCompletionRegression
public import QatlibTests.WalkSearchCompletionRegression
public import QatlibTests.ElementDistinctnessGeneralNextRegression
public import QatlibTests.TriangleNativeCompletionNextRegression
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.Szegedy

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.PaidSzegedyWalkCoreRegression.PaidSzegedyWalkRegression
open QatlibTests.PaidSzegedyWalkCoreRegression
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GraphEnergy.ZeroEnergy
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.BusySpectrum
open Qatlib.Concepts.WalkSearch.TauEmbedding
open Qatlib.Concepts.WalkSearch.Detection
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! This module is the strict consumer of the walk-access construction: it
consumes the clause-37/38/39 endpoints of
`Qatlib.Concepts.QuantumGibbs.FormAlgebra.Szegedy` on concrete
instances, with the empty marked set, the output events and the measured
costs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QuantumAlgorithm
namespace QatlibTests.PaidSzegedyWalkRegression

open Matrix
open _root_
open scoped Classical BigOperators

/-- The clause-37 endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause37Spec := Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause37_endpoint

/-- The clause-38 endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause38Spec := Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause38_endpoint

/-- The clause-39 endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause39Spec := clause39_endpoint

/-- The general-graph setup account on the concrete three-vertex kernel of the
source-detection anchor: the setup word of the general graph is legal, its
matrix and state errors are certified, and its paid ledger is charged. -/
example (k : ℕ) :
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.GeneralGraphSetupAccount 2
      QatlibTests.SourceDetectionCompletionRegression.threeVertexKernel none k :=
  Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.clause37_complete
    QatlibTests.SourceDetectionCompletionRegression.threeVertexKernel none k

/-- The graph-local row oracle of the complete bipartite family at arity `1`. -/
example : EffectiveNeighborProgram
    (2 ^ 1) (2 ^ 0) (by norm_num)
    (bipartiteAdj 1) (bipartiteMarked 1) (bipartiteNeighbor (by norm_num)) :=
  bipartite_effectiveNeighborProgram 1 (by norm_num)

/-- The measured cost consumer: the paid walk ledger of the actual programme
charges the setup word separately from the update step and from the check word,
and the workspace is the doubled width. -/
example : ∃ L : _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.WalkLedger,
    L.setupGates = (coherentRowWord 1).length ∧
      L.setupQueries = 0 ∧
      L.updateGates = 4 ∧ L.updateQueries = 4 ∧
      L.checkGates = ((bipartiteCheckBlocks 1 (by norm_num)).flatMap blockWord).length ∧
      L.checkQueries = 0 ∧
      L.spaceBits = 1 + 1 ∧
      L.bitTime = (1 + 1) * (1 + 1 + 1) + 4 * (1 + 1 + 1) + 1 * (1 + 1 + 1) := by
  obtain ⟨L, hL⟩ := _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.bipartite_walk_ledger 1 (by norm_num)
  exact ⟨L, hL⟩

/-- The real find endpoint of the clause-38 limb: the marked-output mass of the
actual find run decomposes into the per-element output masses over the marked
set, so a successful draw of the run *is* a marked element. -/
example (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : QState (Fin 2 × Fin 2)) :
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindSuccessMass W ψ ({0} : Finset (Fin 2)) 1 1 1
      = ∑ x ∈ ({0} : Finset (Fin 2)),
          _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindElementMass W ψ ({0} : Finset (Fin 2)) 1 1 1 x := by
  exact (_root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.dev_find_endpoint W ψ ({0} : Finset (Fin 2)) 1 1 1).1

/-- The degenerate branch of the clause-38 limb: on the empty marked set the find
run reports no marked element at all, and its marked-output mass is zero. -/
example (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : QState (Fin 2 × Fin 2)) :
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindSuccessMass W ψ (∅ : Finset (Fin 2)) 1 1 1 = 0 := by
  exact (_root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.dev_find_endpoint W ψ (∅ : Finset (Fin 2)) 1 1 1).2.2 rfl

/-- The Johnson relation carrier of the clause-38 limb: the Johnson kernel is
symmetric and non-negative on a ground set of four elements. -/
example : ∀ (s t : _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.JohnsonVertex (Fin 4) 2),
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 s t
      = _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 t s
      ∧ 0 ≤ _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 s t := by
  intro s t
  exact ⟨_root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.johnsonKernel_symm 2 s t,
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.johnsonKernel_nonneg 2 (by norm_num) (by norm_num) s t⟩

/-- The `λ = 1` branch of the Theorem-5 endpoint law of the clause-39 limb: on the
`+1` eigenspace of the bipartite discriminant both signed `τ`-maps vanish, for
the concrete identity frames. -/
example : ∀ u : QState (Fin 2 ⊕ Fin 2),
    bipartiteDiscriminant (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u
      = ((1 : ℝ) : ℂ) • u →
      ∀ s : Bool,
        bipartiteTauLinear (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 s u = 0 :=
  _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.bipartite_tau_endpoint_vanishes_dev
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])

/-- The printed `+I` variant is a shorter program than the corrected one, at
every run length. -/
example : ∀ (I : Type) [Fintype I] [DecidableEq I] (j : I) (K : ℕ),
    (devPlusIProgram j K).length ≤ (detectionProgram j K).length :=
  (clause39_endpoint).2

/-- The printed `+I` variant at a concrete run length: on two vertices and run
length `3` the printed program is strictly shorter than the corrected one, so
it really is a different program. -/
example : (devPlusIProgram (0 : Fin 2) 3).length < (detectionProgram (0 : Fin 2) 3).length := by
  simp [devPlusIProgram, devPlusIWalkWord, devPlusIReflectionWord, detectionProgram,
    detectionWalkWord, detectionReflectionWord]

/-- The residual lists are non-empty: they name the open obligations of the
three endpoints. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause37Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause37Residual]
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause38Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause38Residual]
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause39Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause39Residual]

end QatlibTests.PaidSzegedyWalkRegression
end QuantumAlgorithm
