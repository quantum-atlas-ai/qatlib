/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.MaskedBitQueries
public import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.RestrictedBitQueries
public import Qatlib.Papers.AdversarySrch07.MainResults.OracleLayout

@[expose] public section

/-!
# Coherent bit queries for ordinary and circular ordered search

[ChildsLee2008], §3, pp. 3–4, reduces ordinary ordered search to identification of a
cyclic string and conversely. Split a circular address into an ordinary position and
a half bit. A known XOR on the answer supplies the complementary half. In the reverse
direction, one actual basis query reads the orientation, which selects the half on
which to run the ordinary solver and the label to return. The intermediate readout
is deterministic. Both simulations allow arbitrary finite work registers and
computational-basis readouts with classical postprocessing.
-/

set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryModelSpace.SpaceTransport
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Foundations.PureStateMath.BornBridge

namespace Qatlib.Papers.AdversarySrch07.MainResults

variable {n : ℕ} {W : Type*}

/-- Decode a circular answer to an ordinary marked position, rejecting the other orientation. -/
def ordinaryReadout (hn : 0 < n) (r : Option (Fin (2 * n))) : Option (Fin n) := do
  let x ← r
  let t := decodeCircleLabel hn x
  if t.2 then some t.1 else none

/-- Only the positive circular encoding is accepted as the given ordinary marked position. -/
theorem ordinary_readout_eq_iff (hn : 0 < n) (r : Option (Fin (2 * n))) (w : Fin n) :
    ordinaryReadout hn r = some w ↔ r = some (encodeCircleLabel w true) := by
  cases r with
  | none => simp [ordinaryReadout]
  | some x =>
    obtain ⟨⟨j, b⟩, rfl⟩ := (circleLabelEquiv hn).surjective x
    change ordinaryReadout hn (some (encodeCircleLabel j b)) = some w ↔
      some ((circleLabelEquiv hn) (j, b)) = some ((circleLabelEquiv hn) (w, true))
    cases b <;> simp [ordinaryReadout, decode_encode_circle]

/-- After reading the actual orientation, a correct decoded ordinary position uniquely
identifies the circular input, including its orientation. -/
theorem circle_readout_eq_iff (hn : 0 < n) (x : Fin (2 * n)) (r : Option (Fin n)) :
    r.map (fun w => encodeCircleLabel w (circleOrientation hn x)) = some x ↔
      r = some (decodeCircleLabel hn x).1 := by
  cases r with
  | none => simp
  | some j =>
    obtain ⟨⟨w, b⟩, rfl⟩ := (circleLabelEquiv hn).surjective x
    change (some j).map (fun t => encodeCircleLabel t
      (circleOrientation hn (encodeCircleLabel w b))) = some (encodeCircleLabel w b) ↔ _
    rw [circle_orientation_encoded]
    change some ((circleLabelEquiv hn) (j, b)) = some ((circleLabelEquiv hn) (w, b)) ↔
      some j = some (decodeCircleLabel hn (encodeCircleLabel w b)).1
    simp [decode_encode_circle]

/-- Measured probability of the answer bit in the preliminary query to the nth position.
The answer register starts in zero. -/
noncomputable def orientationWeight (hn : 0 < n) (x : Fin (2 * n)) (b : Bool) : ℝ :=
  MeasureProb
    (Run (BitOracleOn (circleBit x)) [Step.query] (Ket (orientationAddress hn, false)))
    (Finset.univ.filter (fun p : Fin (2 * n) × Bool => p.2 = b))

/-- The preliminary query returns the orientation with probability one, with zero weight
on the other branch. -/
theorem orientation_weight_eq (hn : 0 < n) (x : Fin (2 * n)) (b : Bool) :
    orientationWeight hn x b = if circleOrientation hn x = b then 1 else 0 := by
  rw [orientationWeight, run_query_bitOracleOn_ket]
  by_cases h : circleBit x (orientationAddress hn) = b <;>
    simp [MeasureProb, bornProb_ket, circleOrientation, h]

variable [Fintype W] [DecidableEq W]

/-- Using an ordinary oracle at the low address and a known half-bit XOR reproduces the
whole circular algorithm, with the same final state for every initial state. -/
theorem simulate_circle_run (w : Fin n) (C : Circuit (((Fin n × W) × Bool) × Bool))
    (ψ : QState (((Fin n × W) × Bool) × Bool)) :
    Run (BitOracleOn (fun p : (Fin n × W) × Bool => thresholdBit w p.1.1))
        (maskBitQueries (fun p => p.2) C) ψ =
      Run (BitOracleOn (circleWorkBit (W := W) (encodeCircleLabel w true))) C ψ := by
  rw [run_maskBitQueries]
  congr 2
  funext p
  simpa [circleWorkBit] using
    (circle_bit_encoded_address w true p.2 p.1.1).symm

/-- Every cyclic solver on the native address register yields an ordinary solver with
the same success probability at each marked position and exactly the same query count.
The ordinary black box on the split register is its tensor extension by spectators. -/
theorem simulate_native_circle_identification (hn : 0 < n)
    (C : Circuit ((Fin (2*n) × W) × Bool)) (hC : IsUnitaryCircuit C)
    (ψ : QState ((Fin (2*n) × W) × Bool))
    (readout : ((Fin (2*n) × W) × Bool) → Option (Fin (2*n))) :
    let e := circleWorkRegisterEquiv (n := n) (W := W)
    let word := maskBitQueries (fun p => p.2) (relabelCircuit e.symm C)
    IsUnitaryCircuit word ∧ QueryCount word = QueryCount C ∧ ∀ w : Fin n,
      MeasureProb (Run (relabelGate (thresholdWorkRegisterEquiv (W := W)).symm
        (TensorGate (BitOracleOn (thresholdBit w)) (1 : Matrix (W × Bool) (W × Bool) ℂ)))
        word (relabelState e.symm ψ))
        ((Finset.univ.filter (fun v => ordinaryReadout hn (readout v) = some w)).map
          e.symm.toEmbedding) =
      MeasureProb (Run (BitOracleOn (fun z : Fin (2*n) × W =>
        circleBit (encodeCircleLabel w true) z.1)) C ψ)
        (Finset.univ.filter (fun v => readout v = some (encodeCircleLabel w true))) := by
  dsimp only
  refine ⟨(isUnitaryCircuit_maskBitQueries _ _).2 ((splitCircleCircuit_resources C).1.2 hC),
    (queryCount_maskBitQueries _ _).trans (splitCircleCircuit_resources C).2, ?_⟩
  intro w
  rw [← bitOracleOn_thresholdWork]
  simp only [ordinary_readout_eq_iff, simulate_circle_run, measureProb_run_splitCircleCircuit]

/-- The unconditional success probability of the two-stage circular identification
protocol. A measured orientation controls the initial address half and output decoding. -/
noncomputable def circleIdentificationProb (hn : 0 < n) (x : Fin (2*n))
    (C : Circuit ((Fin n × W) × Bool)) (ψ : QState ((Fin n × W) × Bool))
    (readout : ((Fin n × W) × Bool) → Option (Fin n)) : ℝ :=
  ∑ b : Bool, orientationWeight hn x b *
    MeasureProb (Run (BitOracleOn (fun z : Fin (2*n) × W => circleBit x z.1))
      (relabelCircuit circleWorkRegisterEquiv (restrictedBitCircuit C))
      (relabelState circleWorkRegisterEquiv (restrictedBitState (!b) ψ)))
      ((restrictedBitEvent (Finset.univ.filter
        (fun z => (readout z).map (fun w => encodeCircleLabel w b) = some x))).map
          circleWorkRegisterEquiv.toEmbedding)

/-- The preliminary orientation query followed by the lifted ordinary solver costs Q+1
queries on every branch and has exactly the success probability of the ordinary solver
at the marked position. -/
theorem simulate_threshold_identification (hn : 0 < n)
    (C : Circuit ((Fin n × W) × Bool)) (hC : IsUnitaryCircuit C)
    (ψ : QState ((Fin n × W) × Bool)) (readout : ((Fin n × W) × Bool) → Option (Fin n)) :
    IsUnitaryCircuit (relabelCircuit circleWorkRegisterEquiv (restrictedBitCircuit C)) ∧
    QueryCount ([Step.query] : Circuit (Fin (2*n) × Bool)) +
      QueryCount (relabelCircuit circleWorkRegisterEquiv (restrictedBitCircuit C)) =
        QueryCount C + 1 ∧
    ∀ x : Fin (2*n), circleIdentificationProb hn x C ψ readout =
      MeasureProb (Run (BitOracleOn (fun p : Fin n × W =>
        thresholdBit (decodeCircleLabel hn x).1 p.1)) C ψ)
        (Finset.univ.filter (fun v => readout v = some (decodeCircleLabel hn x).1)) := by
  have htransport := relabelCircuit_legality_resources circleWorkRegisterEquiv
    (restrictedBitCircuit C)
  refine ⟨htransport.1.2 (isUnitaryCircuit_restrictedBitCircuit hC), ?_, ?_⟩
  · rw [htransport.2.1, queryCount_restrictedBitCircuit]
    change 1 + QueryCount C = QueryCount C + 1
    omega
  intro x
  have hbits : (fun p : Fin n × W => circleWorkBit x (p, !(circleOrientation hn x))) =
      fun p => thresholdBit (decodeCircleLabel hn x).1 p.1 := by
    funext p
    rw [threshold_bit_eq_circle hn x p.1]
    cases circleOrientation hn x <;> rfl
  simp only [circleIdentificationProb, orientation_weight_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, measureProb_run_nativeCircleCircuit,
    measureProb_run_restrictedBitCircuit, hbits,
    circle_readout_eq_iff]

end Qatlib.Papers.AdversarySrch07.MainResults
