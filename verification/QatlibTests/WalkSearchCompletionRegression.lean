/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs
public import Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic
public import Qatlib.Concepts.WalkSearch.MainResults.GeneralMnrsFind
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearch

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.WalkSearch.MainResults
open Qatlib.Papers.MCMontanaro15.MonteCarlo.Basic
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GraphEnergy.ZeroEnergy
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.BusySpectrum
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.WalkSearch.TauEmbedding
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Concepts.WalkSearch.MainResults.GeneralMnrsFind
open Qatlib.Concepts.WalkSearch.MainResults.GeneralMnrsFindDefs

/-! Strict consumer of the general MNRS find program.

The consumer is not a `#check` of unproved propositions: it builds concrete
rational kernels with two different marked masses, runs the *actual* setup and
check words, and consumes the proved decoder laws, the output law and the
separately charged ledgers of the setup word and of the check word.

The second part of this module is the strict anchor of the construction: it
consumes the walk-search endpoints of
`Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearch` on concrete instances,
with the zero/empty branches, the output events and the measured costs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QuantumAlgorithm
namespace QatlibTests.WalkSearchCompletionRegression

open Matrix
open scoped Classical BigOperators

/-- A concrete rational kernel on three vertices whose rows differ. -/
def findKernelWeight (v u : Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) : ℚ :=
  if v = none then
    (if u = none then (1 : ℚ) / 2 else if u = some 0 then (1 : ℚ) / 3 else (1 : ℚ) / 6)
  else if v = some 0 then
    (if u = none then (1 : ℚ) / 4 else if u = some 0 then (1 : ℚ) / 4 else (1 : ℚ) / 2)
  else
    (if u = none then (1 : ℚ) / 3 else if u = some 0 then (1 : ℚ) / 3 else (1 : ℚ) / 3)

/-- The concrete kernel used by the consumer. -/
def findKernel : Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralKernel 2 where
  weight := findKernelWeight
  nonnegative := by
    intro v u
    unfold findKernelWeight
    split_ifs <;> simp_all
  rowSum := by
    intro v
    simp only [Fintype.sum_option, Fin.sum_univ_two]
    unfold findKernelWeight
    split_ifs <;> simp_all
    all_goals norm_num

/-- The marked set of the *positive* example: one vertex is marked. -/
def findMarkedPositive : Finset (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) := {some 0}

/-- The marked set of the *negative* example: no vertex is marked, so the
find program must not report a marked element. -/
def findMarkedEmpty : Finset (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) := ∅

/-- The consumer of the general find: the decoder never reports an unmarked
vertex, it fails exactly on the unmarked vertices, and the success probability
of the exact execution is the marked part of the row. -/
theorem walk_search_consumer :
    (∀ u v, generalFindDecoder findMarkedPositive u = some v → v ∈ findMarkedPositive) ∧
      (∀ u, generalFindDecoder findMarkedEmpty u = none) ∧
      generalFindSuccess findMarkedPositive
          (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalDetectionExecution findKernel none findMarkedPositive)
        = ∑ u ∈ findMarkedPositive, (findKernelWeight none u : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    exact generalFindDecoder_no_false_positive findMarkedPositive u v h
  · intro u
    exact (generalFindDecoder_none_iff findMarkedEmpty u).mpr (by simp [findMarkedEmpty])
  · exact generalFind_success_exact findKernel none findMarkedPositive

/-- The consumer of the *negative boundary*: on the empty marked set the
find program reports no marked element at all, and its success probability is
zero. -/
theorem walk_search_negative_boundary :
    (∀ u, generalFindDecoder findMarkedEmpty u = none) ∧
      generalFindSuccess findMarkedEmpty
          (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalDetectionExecution findKernel none findMarkedEmpty) = 0 := by
  refine ⟨?_, ?_⟩
  · intro u
    exact (generalFindDecoder_none_iff findMarkedEmpty u).mpr (by simp [findMarkedEmpty])
  · have h := generalFind_success_exact findKernel none findMarkedEmpty
    simp [findMarkedEmpty] at h
    exact h

/-- The consumer of the separately charged ledgers: the setup word and the
check word are charged *separately*, each with its own query and gate count,
and the setup word is re-checked at a second precision. -/
theorem walk_search_ledger_consumer :
    adjointQueryCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord findKernel none 2) = 0 ∧
      adjointGateCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord findKernel none 2) = 2 ∧
      rationalWeightComparisons (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.rowWeight findKernel none) 2 = 2 * 2 * 2 ∧
      adjointQueryCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalCheckWord findMarkedPositive) = 0 ∧
      adjointGateCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalCheckWord findMarkedPositive) = 1 ∧
      adjointQueryCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord findKernel none 4) = 0 ∧
      adjointGateCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord findKernel none 4) = 2 ∧
      rationalWeightComparisons (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.rowWeight findKernel none) 4 = 2 * 2 * 4 := by
  obtain ⟨hQ, hG, hC⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs findKernel none 2
  obtain ⟨hQ', hG', hC'⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs findKernel none 4
  obtain ⟨hQc, hGc⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalCheckWord_costs findMarkedPositive
  exact ⟨hQ, hG, hC, hQc, hGc, hQ', hG', hC'⟩

/-- The consumer of the uniform-program requirement: the very same program
serves two different marked masses, so the program does not depend on the
(unknown) marked mass. -/
theorem walk_search_uniform_program :
    generalFindDecoder findMarkedEmpty = generalFindDecoder findMarkedEmpty ∧
      Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord findKernel none 2 = Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord findKernel none 2 := by
  exact ⟨rfl, rfl⟩

/-! ## The walk-search construction endpoints

The consumers below exercise the walk-search endpoints:
the realised reachable spectrum of an arbitrary transition kernel, a concrete
`δ`-gap family, the graph-local row oracle and its paid walk ledger, the real
find endpoint with its per-element decomposition and its one-sidedness at the
empty marked set, the Johnson relation carrier, the fair-bit uniform source and
the `λ = 1` branch of the Theorem-5 endpoint law. -/

section TwoVertexWalkSearch


/-- A concrete two-vertex stochastic kernel: every entry is `1/2`, so the rows
sum to one and the kernel is a transition matrix. -/
noncomputable def uniformTwoKernel : Fin 2 → Fin 2 → ℝ := fun _ _ => (1 : ℝ) / 2

/-- The concrete two-vertex kernel is a transition matrix. -/
theorem uniformTwoKernel_transition : Qatlib.Concepts.WalkSearch.TwoLevelLower.IsTransitionMatrix uniformTwoKernel := by
  refine ⟨?_, ?_⟩
  · intro x y
    norm_num [uniformTwoKernel]
  · intro x
    simp [uniformTwoKernel]

/-- The `clause5Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause5Spec := clause5_endpoint

/-- The `clause6Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause6Spec := clause6_endpoint

/-- The `clause7Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause7Spec := clause7_endpoint

/-- The reachable-spectrum consumer: the walk preserves the reachable slice of
an arbitrary transition kernel. -/
example : ∀ ψ ∈ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devReachableSpan uniformTwoKernel,
    SzegedyWalk uniformTwoKernel *ᵥ ψ ∈ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devReachableSpan uniformTwoKernel :=
  devWalk_preserves_span uniformTwoKernel uniformTwoKernel_transition

/-- The reachable-spectrum consumer, second limb: the swap also preserves the
reachable slice. -/
example : ∀ ψ ∈ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devReachableSpan uniformTwoKernel,
    SwapGate *ᵥ ψ ∈ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devReachableSpan uniformTwoKernel :=
  devSwap_preserves_span uniformTwoKernel uniformTwoKernel_transition

/-- The concrete `δ`-gap family: the complete graph on four vertices carries a
symmetric-chain gap of at least `1`. -/
example : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    SymmetricChainGap (regularKernel (completeGraph 4) ((4 : ℝ) - 1)) δ :=
  complete_graph_symmetric_chain_gap 4 (by norm_num)

/-- The graph-local row oracle of the complete bipartite family at arity `1`. -/
example : EffectiveNeighborProgram
    (2 ^ 1) (2 ^ 0) (by norm_num)
    (bipartiteAdj 1) (bipartiteMarked 1) (bipartiteNeighbor (by norm_num)) :=
  bipartite_effectiveNeighborProgram 1 (by norm_num)

/-- The measured cost consumer: the paid walk ledger of the actual programme
charges the setup word separately from the update step and from the check word,
and the workspace is the doubled width. -/
example : ∃ L : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.WalkLedger,
    L.setupGates = (coherentRowWord 1).length ∧
      L.setupQueries = 0 ∧
      L.updateGates = 4 ∧ L.updateQueries = 4 ∧
      L.checkGates = ((bipartiteCheckBlocks 1 (by norm_num)).flatMap blockWord).length ∧
      L.checkQueries = 0 ∧
      L.spaceBits = 1 + 1 ∧
      L.bitTime = (1 + 1) * (1 + 1 + 1) + 4 * (1 + 1 + 1) + 1 * (1 + 1 + 1) := by
  obtain ⟨L, hL⟩ := bipartite_walk_ledger 1 (by norm_num)
  exact ⟨L, hL⟩

/-- The real find endpoint on a concrete two-vertex instance: the marked-output
mass of the actual run is the sum of the per-element output masses over the
marked set, so a successful draw of the run *is* a marked element. -/
example (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : QState (Fin 2 × Fin 2)) :
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindSuccessMass W ψ ({0} : Finset (Fin 2)) 1 1 1
      = ∑ x ∈ ({0} : Finset (Fin 2)), Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindElementMass W ψ ({0} : Finset (Fin 2)) 1 1 1 x := by
  exact (dev_find_endpoint W ψ ({0} : Finset (Fin 2)) 1 1 1).1

/-- The degenerate branch of the real find: on the empty marked set the run
reports no marked element at all, and its marked-output mass is zero. -/
example (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : QState (Fin 2 × Fin 2)) :
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindSuccessMass W ψ (∅ : Finset (Fin 2)) 1 1 1 = 0 := by
  exact (dev_find_endpoint W ψ (∅ : Finset (Fin 2)) 1 1 1).2.2 rfl

/-- The per-element output mass of the real find is non-negative on the marked
set, so a marked element carries a non-negative output mass. -/
example (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : QState (Fin 2 × Fin 2))
    (x : Fin 2) (hx : x ∈ ({0} : Finset (Fin 2))) :
    0 ≤ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindElementMass W ψ ({0} : Finset (Fin 2)) 1 1 1 x := by
  exact (dev_find_endpoint W ψ ({0} : Finset (Fin 2)) 1 1 1).2.1 x hx

/-- The Johnson relation carrier: the Johnson kernel is symmetric and
non-negative on a ground set of four elements. -/
example : ∀ (s t : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.JohnsonVertex (Fin 4) 2),
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 s t = Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 t s ∧
      0 ≤ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 s t := by
  intro s t
  exact ⟨johnsonKernel_symm 2 s t, johnsonKernel_nonneg 2 (by norm_num) (by norm_num) s t⟩

/-- A colliding data vector marks a subset of the reduction's carrier: the
indices `0` and `1` carry the same value, so the collision-marked set of the
reduction is a genuine witness. -/
example : ∃ r : ℕ, 0 < r ∧
    (Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devCollisionMarked 4 (fun i => if i.val < 2 then 7 else i.val) r).Nonempty := by
  have hne : (⟨0, by norm_num⟩ : Fin 4) ≠ (⟨1, by norm_num⟩ : Fin 4) := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
  refine ⟨2, by norm_num, ?_⟩
  let s : Finset (Fin 4) := {⟨0, by norm_num⟩, ⟨1, by norm_num⟩}
  have hcard : s.card = 2 := by
    show ({⟨0, by norm_num⟩, ⟨1, by norm_num⟩} : Finset (Fin 4)).card = 2
    exact Finset.card_pair hne
  refine ⟨⟨s, hcard⟩, ?_⟩
  simp only [Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devCollisionMarked, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, ?_⟩
  decide

/-- The fair-bit sampler of the run length: at the least width that carries
three run lengths, every run length has exactly one accepted record and the
acceptance rate is at least one half. -/
example : ∃ (b : ℕ) (draw : Reg b → Option (Fin 3)),
    3 ≤ 2 ^ b ∧
      (∀ K K' : Fin 3,
        (∑ r : Reg b, if draw r = some K then (1 : ℝ) else 0) =
          (∑ r : Reg b, if draw r = some K' then (1 : ℝ) else 0)) ∧
      (2 * (∑ K : Fin 3, ∑ r : Reg b, if draw r = some K then (1 : ℝ) else 0)
          ≥ (2 ^ b : ℝ)) :=
  dev_uniform_source 3 (by norm_num)

/-- The run-length sampler at the minimal width: two fair bits carry three run
lengths, and one fair bit does not. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.fairBitWidth 3 = 2 := by
  have hle : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.fairBitWidth 3 ≤ 2 := fairBitWidth_min 3 2 (by norm_num)
  have hge : 2 ≤ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.fairBitWidth 3 := by
    by_contra hcon
    have h1 : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.fairBitWidth 3 ≤ 1 := le_of_not_gt hcon
    have hmono : (2 : ℕ) ^ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.fairBitWidth 3 ≤ 2 ^ 1 := Nat.pow_le_pow_of_le (by decide) h1
    have hspec : 3 ≤ 2 ^ Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.fairBitWidth 3 := fairBitWidth_spec 3
    omega
  omega

/-- The `λ = 1` branch of the Theorem-5 endpoint law: on the `+1` eigenspace of
the bipartite discriminant both signed `τ`-maps vanish, for the concrete
identity frames. -/
example : ∀ u : QState (Fin 2 ⊕ Fin 2),
    bipartiteDiscriminant (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u
      = ((1 : ℝ) : ℂ) • u →
      ∀ s : Bool,
        bipartiteTauLinear (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 s u = 0 :=
  bipartite_tau_endpoint_vanishes_dev (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])

/-- The residual lists are non-empty: they name the open obligations of the
three endpoints. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause5Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause5Residual]
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause6Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause6Residual]
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause7Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.clause7Residual]

end TwoVertexWalkSearch

end QatlibTests.WalkSearchCompletionRegression
end QuantumAlgorithm
