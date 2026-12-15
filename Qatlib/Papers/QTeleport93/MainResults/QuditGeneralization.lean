/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.QuditTeleportationProtocol
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.QuditTeleportationInstrument
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.CountedQuditTeleportation
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

@[expose] public section

/-!
# Teleportation in arbitrary positive dimension

This module presents the finite dimensional protocol of [BennettEtAl1993Teleportation] through
its shared resource, Weyl operators, measurement branches, and corrections.
`qudit_instrument_identity_and_conditional_recovery` packages the actual branches as an instrument whose forgotten
channel is the identity and whose conditional states recover the input.

The results also preserve finite reference systems, encode outcome pairs as fixed width bit
strings, and record the observed program's branch and operation counts. Concrete consumers check
the qutrit and one dimensional cases.

## Main statements

* `qudit_kraus_completeness_and_corrected_branch` proves completeness and identifies each corrected branch
  with the input scaled by `1 / n^2`.
* `qudit_instrument_identity_and_conditional_recovery` gives the instrument and conditional recovery laws.
* `qudit_reference_branch_scaling_and_recovery` proves recovery with an untouched reference.
* `qudit_fixed_width_message_encoding` and `qudit_program_well_formed_and_leaf_costs` describe messages and
  program counts.

## References

* [Bennett et al., 1993][BennettEtAl1993Teleportation]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix

namespace Qatlib.Papers.QTeleport93.MainResults.QuditGeneralization

/-- In every positive dimension, the shared qudit resource is normalized, its initial frame is
an isometry, and the Weyl and controlled addition gates are unitary. -/
theorem qudit_resource_normalized_and_weyl_gates_unitary :
    ∀ (n : ℕ) [NeZero n],
      Normalized (quditResource n) ∧ IsIsometry (quditInitialFrame n) ∧
      (∀ b : ZMod n, quditX n b ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      (∀ a : ZMod n, quditZ n a ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      quditSUM n ∈ Matrix.unitaryGroup (Fin n × Fin n) ℂ :=
  qudit_resource_and_weyl_access_laws

/-- Identifies the prepared resource frame and each qudit branch as a scaled Weyl operator whose
prescribed correction yields `1 / n` times the identity. -/
theorem qudit_decoded_weyl_branches_and_corrections :
    ∀ (n : ℕ) [NeZero n] (r : QuditTriple n) (j : Fin n),
      quditPreparedFrame n (quditRegisterEquiv n r) j =
        (if r.1.1 = j then quditResource n (r.1.2, r.2) else 0) ∧
      ∀ o : Fin n × Fin n,
        quditBranchKraus n o = (1 / (n : ℂ)) •
          (quditX n ((ZMod.finEquiv n) o.2) * quditZ n (-((ZMod.finEquiv n) o.1))) ∧
        quditCorrection n o * quditBranchKraus n o = (1 / (n : ℂ)) • (1 : Operator n) :=
  qudit_actual_resource_decoding_and_correction

/-- The raw and corrected Kraus families are complete, and each actual corrected branch equals
both its Kraus conjugation map and the input scaled by `1 / n^2`. -/
theorem qudit_kraus_completeness_and_corrected_branch :
    ∀ (n : ℕ) [NeZero n],
      (∑ o : Fin n × Fin n, (quditBranchKraus n o)ᴴ * quditBranchKraus n o) = 1 ∧
      (∑ o : Fin n × Fin n, (quditCorrection n o * quditBranchKraus n o)ᴴ *
        (quditCorrection n o * quditBranchKraus n o)) = 1 ∧
      ∀ (rho : Operator n) (o : Fin n × Fin n),
        quditActualBranchCore n o rho =
          conjBranch (quditCorrection n o * quditBranchKraus n o) rho ∧
        quditActualBranchCore n o rho = (1 / (n : ℂ) ^ 2) • rho :=
  qudit_actual_kraus_complete_and_branch_bridge

/-- In positive dimension, the actual branches form an instrument with identity forgotten
channel, uniform outcome probabilities `1 / n^2`, and conditional recovery of every density
operator [BennettEtAl1993Teleportation]. -/
theorem qudit_instrument_identity_and_conditional_recovery :
    ∀ (n : ℕ) [NeZero n],
      ∃ I : Instrument (Fin n × Fin n) n n,
        (∀ (rho : Operator n) (o : Fin n × Fin n),
          I.branch o rho = quditActualBranchCore n o rho) ∧
        (∀ rho : Operator n, I.forget.map rho = rho) ∧
        (∀ (rho : Operator n) (_hrho : IsDensityOperator rho) (o : Fin n × Fin n),
          instrumentProb I rho o = 1 / (n : ℝ) ^ 2 ∧
          ∀ hp : 0 < instrumentProb I rho o, I.conditionalState rho o hp = rho) :=
  qudit_actual_instrument_and_conditional_recovery

/-- With any finite reference, each actual qudit branch scales the joint operator by `1 / n^2`,
and summing the branches recovers it exactly [BennettEtAl1993Teleportation]. -/
theorem qudit_reference_branch_scaling_and_recovery :
    ∀ (n R : ℕ) [NeZero n] (X : Matrix (Fin n × Fin R) (Fin n × Fin R) ℂ),
      (∀ o : Fin n × Fin n, quditActualReferenceCore n R o X = (1 / (n : ℂ) ^ 2) • X) ∧
      (∑ o : Fin n × Fin n, quditActualReferenceCore n R o X) = X :=
  qudit_actual_entangled_reference_recovery

/-- When `n ≤ 2 ^ k`, each outcome pair has a decodable `2 * k` bit encoding, the encoding is
injective, and the outcome count is `n * n`. -/
theorem qudit_fixed_width_message_encoding :
    ∀ (n k : ℕ) (_hwidth : n ≤ 2 ^ k),
      (∀ o : Fin n × Fin n,
        (quditMessage n k o).length = 2 * k ∧
          quditDecodeMessage n k (quditMessage n k o) = some o) ∧
      Function.Injective (quditMessage n k) ∧
      Fintype.card (Fin n × Fin n) = n * n ∧
      n ≤ 2 ^ (Nat.clog 2 n) :=
  qudit_actual_fixed_width_message

/-- The observed qudit program is well formed with `n * n` specified Kraus leaves, each accepted
and recording zero queries, six gates, one measurement, and its outcome label. -/
theorem qudit_program_well_formed_and_leaf_costs :
    ∀ (n : ℕ) [NeZero n],
      observedWellFormed (quditProgram n) ∧
      observedLeafCount (quditProgram n) = n * n ∧
      observedKrausLeaves 1 (quditProgram n) =
        List.ofFn (fun k : Fin (n * n) =>
          quditProgramLeaf n ((quditOutcomeEquiv n).symm k)) ∧
      ∀ o : Fin n × Fin n,
        (quditProgramLeaf n o).accepted = true ∧
          (quditProgramLeaf n o).queries = 0 ∧
          (quditProgramLeaf n o).gates = 6 ∧
          (quditProgramLeaf n o).measurements = 1 ∧
          (quditProgramLeaf n o).outcomes =
            [(n * n, ((quditOutcomeEquiv n) o).val)] :=
  qudit_actual_program_legality_and_counts

/-- Collects qutrit density, marginal, reference recovery, and message decoding checks,
including a raw branch that is not the corrected scalar identity branch. It also shows that
the unique one dimensional actual branch is the identity. -/
theorem qutrit_and_one_dimensional_teleportation_examples :
    IsDensityOperator (relabelGate (quditOutcomeEquiv 3) (quditEntangledDensity 3)) ∧
    Matrix.traceLeft (quditEntangledDensity 3) = (1 / 3 : ℂ) • (1 : Operator 3) ∧
    conjBranch (quditBranchKraus 3 (0, 1))
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3))) ≠
      (1 / 9 : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) ∧
    (∑ o : Fin 3 × Fin 3,
      quditActualReferenceCore 3 3 o (quditEntangledDensity 3)) = quditEntangledDensity 3 ∧
    (∀ o : Fin 3 × Fin 3,
      quditDecodeMessage 3 2 (quditMessage 3 2 o) = some o) ∧
    (∀ rho : Operator 1, quditActualBranchCore 1 (0, 0) rho = rho) :=
  qudit_qutrit_entangled_and_trivial_consumers

end Qatlib.Papers.QTeleport93.MainResults.QuditGeneralization
