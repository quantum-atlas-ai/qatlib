/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.AddressedRbs

/-!
# Warm-start preparation on the physical register

We execute the ordered list of beam splitters from the warm-start
architecture in [GroundDBrak24]. The ten-site specialization recovers
every address of the existing layout, including repeated wire pairs.
The input X gates and the complete list of subsequent rotations are
tracked in the same gate vocabulary as the optimization word.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.RbsNetwork

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Reflection (count pair)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open SegmentProgram BondEdges AddressedRbs

variable {n : ℕ}

/-- Drive the initial excitations on the first half of the sites. -/
def initial (n : ℕ) : List (ReflectionGate n) :=
  ordered fun i : Fin (n/2) => [.inl (⟨i.val, by omega⟩, PauliX)]

/-- Preparing the initial computational basis string needs no pair gates. -/
theorem initial_spec (n : ℕ) :
    Realizes (initial n) 0
      (List.ofFn fun i : Fin (n/2) => wireGate n ⟨i.val, by omega⟩ PauliX).prod := by
  rw [← Nat.mul_zero (n/2)]
  apply ordered_spec
  intro i
  refine ⟨by simp [reflectionLegal, reflectionGateLegal, pauliX_unitary], rfl, ?_⟩
  simp [reflectionProgramMatrix, reflectionGateMatrix]

/-- Emit each beam splitter in the indicated chronological order. -/
def network : List (Edge n) → (ℕ → ℝ) → List (ReflectionGate n)
  | [], _ => []
  | e :: es, θ => beamWord e (θ 0) ++ network es (fun i => θ (i+1))

/-- The ideal matrix product of the beam splitters placed at their true addresses. -/
def networkMatrix : List (Edge n) → (ℕ → ℝ) → RegOp n
  | [], _ => 1
  | e :: es, θ =>
    networkMatrix es (fun i => θ (i+1)) *
      partitionLift (BondEmbedding.splitPair e.distinct)
        (asBond (RbsCompilation.beamSplitter (θ 0)))

/-- The whole emitted network acts by the exact matrix product and
charges two entangling gates per occurrence. -/
theorem network_spec (es : List (Edge n)) (θ : ℕ → ℝ) :
    Realizes (network es θ) (2 * es.length) (networkMatrix es θ) := by
  induction es generalizing θ with
  | nil => simp [network, networkMatrix, Realizes, reflectionLegal, count, reflectionProgramMatrix]
  | cons e es ih =>
    rw [network, networkMatrix, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (beam_execution e (θ 0)).append (ih _)

/-- Fill half the sites and then apply the beam-splitter network. -/
def warm (es : List (Edge n)) (θ : ℕ → ℝ) : List (ReflectionGate n) :=
  initial n ++ network es θ

/-- The actual warm start includes both the input preparation and every
beam splitter, in particular when some prescribed angles are zero. -/
theorem warm_execution (es : List (Edge n)) (θ : ℕ → ℝ) :
    Realizes (warm es θ) (2 * es.length)
      (networkMatrix es θ *
        (List.ofFn fun i : Fin (n/2) => wireGate n ⟨i.val, by omega⟩ PauliX).prod) := by
  have h := (initial_spec n).append (network_spec es θ)
  rw [zero_add] at h
  exact h

/-- Recover the two numeric addresses used by the original gate ledger. -/
def addresses (e : Edge n) : CzAccounting.WirePair := (e.a.val,e.b.val)

/-- Read a numeric address pair only if both sites exist and are distinct. -/
def readEdge (n : ℕ) (w : CzAccounting.WirePair) : Option (Edge n) :=
  if h : w.1 < n ∧ w.2 < n ∧ w.1 ≠ w.2 then
    some ⟨⟨w.1,h.1⟩,⟨w.2,h.2.1⟩,fun he => h.2.2 (congrArg Fin.val he)⟩
  else none

/-- The actual ten-site warm-start address list after bounds checking. -/
def tenEdges (layers : ℕ) : List (Edge 10) :=
  (CzAccounting.warmRbsWord 10 layers).filterMap (readEdge 10)

/-- No occurrence is lost, moved, deduplicated or assigned a new address. -/
theorem ten_addresses (layers : ℕ) :
    (tenEdges layers).map addresses = CzAccounting.warmRbsWord 10 layers := by
  have h : ((CzAccounting.periodicLayer 10).filterMap (readEdge 10)).map addresses =
      CzAccounting.periodicLayer 10 := by decide
  unfold tenEdges
  induction layers with
  | zero => rfl
  | succ layers ih =>
    rw [CzAccounting.warmRbsWord, List.filterMap_append, List.map_append, h, ih]

/-- The addressed circuit has forty CZ instructions per layer on ten sites. -/
theorem ten_cost (layers : ℕ) (θ : ℕ → ℝ) :
    reflectionLegal (warm (tenEdges layers) θ) ∧
    count pair (warm (tenEdges layers) θ) = 40 * layers ∧
    BondCZ.czCount (BondCZ.translate (warm (tenEdges layers) θ)) = 40 * layers := by
  have hl := congrArg List.length (ten_addresses layers)
  rw [List.length_map, CzAccounting.warm_rbs_length, CzAccounting.ten_wire_layer_length] at hl
  have h := warm_execution (tenEdges layers) θ
  exact ⟨h.1,h.2.1.trans (by omega),h.cz.2.1.trans (by omega)⟩

end Qatlib.Papers.GroundDBrak24.MainResults.RbsNetwork
