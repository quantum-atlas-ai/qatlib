/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding Qatlib.Concepts.CodingDecoding.CssTesters Qatlib.Concepts.CodingDecoding.CssTesters.CssCode Qatlib.Concepts.CodingDecoding.CssTesters.CssTester Qatlib.Concepts.CodingDecoding.CssTesters.LogicalNonscalarRestriction
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssRecovery

/-!
# Strict construction consumers

This file is the **strict consumer** of the package
(`QatlibTests.CodingDecodingCompletionRegression`): under its own namespace
`QatlibTests.CodingDecodingCompletionRegression` it directly consumes the
actual constructions, the actual decoder, and the actual conclusions of
`Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding`.

What is actually consumed here:

* **The concrete encoding, syndrome extraction, the recovery channel,
  error-correction correctness, logical/reference preservation, and costs**
  * `steaneH_mul_transpose`: the concrete `3 × 7` Hamming check matrix is
    self-orthogonal (the CSS compatibility condition) — this is the actual
    reason `steaneData` is a CSS code;
  * `steaneData_encodedQubits`: the Steane code encodes `7` qubits and `1`
    logical qubit;
  * `steaneDecoder_corrects_weight_one`: under the exact syndrome the concrete
    decoder **fully corrects** any Pauli error of **weight ≤ 1** (`X`/`Z`/`Y`)
    (the residual is identically the zero label);
  * `steaneDecoder_correctsUpTo`: `CorrectsUpTo steaneDecoder 1`;
  * `steaneDecoder_minimumWeightSound`: **minimum-weight soundness** — the cost
    of the correction never exceeds the weight of the actual error;
  * `steaneStabilizerLabel_preserves` / `steaneResidual_preserves`:
    **stabilizer labels preserve the logical and reference states**;
  * `steaneRecoveryCost` / `steaneRecoveryReceipt`: the ledger and receipts of
    the **actually executed** gate/measurement/classical-decoding costs.
* **Explicit CSS/LDPC families and noisy-syndrome decoding**
  * `steaneFamily` is itself an explicit constant CSS family (`7` qubits,
    `3 + 3` checks);
  * `steaneDecoder_singleShot`: `CorrectsSingleShotNoisyUpTo steaneDecoder 1 0`
    (the single-shot noisy radius);
  * `steaneDecoder_succeeds_on_true_syndrome`: the **success** statement.
* **Finite local random/adversarial noise, logical gadgets, composed error
  resources, and space-time budgets**
  * `steaneNoiseLaw_sum_one` / `steaneNoiseLaw_adversarial`: the total mass of
    the **independent local noise law** and the **adversarial fault budget**;
  * `steaneRoundGadget_idealCorrect` / `steaneRoundGadget_faultTolerant`: the
    **ideal correctness** of the logical gadget and its **fault tolerance at
    level `1`**;
  * `steaneCumulativeSpaceTime` / `steanePeakSpace` / `steaneComposedErrWindow`
    / `steaneComposedFailureMass`: **composed error resources and space-time
    budgets**;
  * `steaneFtRealization`: a **fault-tolerant realization** of a fixed code, a
    fixed decoder, and a fixed gadget list.
-/

set_option autoImplicit false

namespace QatlibTests.CodingDecodingCompletionRegression

open Matrix

/-! ## The concrete CSS code and the concrete decoder -/

/-- The concrete `3 × 7` Hamming check matrix is self-orthogonal (the CSS compatibility condition). -/
example : steaneData.hX * steaneData.hZᵀ = 0 := steaneH_mul_transpose

/-- The Steane code encodes `7` qubits and `1` logical qubit. -/
example : steaneData.encodedQubits = 1 := steaneData_encodedQubits

/-- The check matrix sends a basis vector to the corresponding column — the word-level transport of syndromes. -/
example (i : Fin 7) : steaneH *ᵥ (unitLabel i) = steaneCol i :=
  steaneH_mulVec_single i

/-- Under the exact syndrome, the concrete decoder **fully corrects** any Pauli error of weight ≤ 1. -/
example (e : PauliLabel (Fin 7)) (h : pauliWeight e.1 e.2 ≤ 1) :
    steaneCorr (pauliSyndrome steaneData e) = e :=
  steaneDecoder_corrects_weight_one e h

/-- `CorrectsUpTo steaneDecoder 1`. -/
example : CorrectsUpTo steaneDecoder 1 := steaneDecoder_correctsUpTo

/-- The residual after correction is identically the zero label. -/
example (e : PauliLabel (Fin 7)) (h : pauliWeight e.1 e.2 ≤ 1) :
    residualLabel steaneDecoder e = (0, 0) :=
  steaneDecoder_residual_zero e h

/-- Minimum-weight soundness. -/
example : MinimumWeightSound steaneDecoder := steaneDecoder_minimumWeightSound

/-- The zero label is a stabilizer label of the Steane code. -/
example : IsStabilizerLabel steaneData (0, 0) := steaneIsStabilizerLabel_zero

/-! ## Preservation of the logical and reference states -/

/-- Stabilizer labels preserve the logical and reference states. -/
example (e : PauliLabel (Fin 7)) (he : IsStabilizerLabel steaneData e) :
    LogicalReferencePreserved steaneData e :=
  steaneStabilizerLabel_preserves e he

/-- The residual after correction preserves the logical and reference states. -/
example (e : PauliLabel (Fin 7)) (h : pauliWeight e.1 e.2 ≤ 1) :
    LogicalReferencePreserved steaneData (residualLabel steaneDecoder e) :=
  steaneResidual_preserves e h

/-! ## Costs and receipts of the executed correction -/

/-- The cost ledger of a correction round. -/
example (η : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    (recoveryCost steaneData steaneDecoder η).gates
        = syndromeExtractionGates steaneData + correctionGates (steaneCorr η) ∧
      (recoveryCost steaneData steaneDecoder η).measurements = syndromeMeasurements steaneData ∧
      (recoveryCost steaneData steaneDecoder η).classicalTime = steaneDecoder.decodeTime η :=
  steaneRecoveryCost η

/-- A genuine correction round comes with a receipt. -/
example (e : PauliLabel (Fin 7)) :
    ∃ r : RecoveryReceipt steaneData steaneDecoder, r.Realizes e :=
  steaneRecoveryReceipt e

/-! ## The explicit family and the noisy-syndrome decoder -/

/-- The member of the explicit CSS family is the concrete Steane code. -/
example : steaneFamily.code 1 = steaneData := rfl

/-- The single-shot noisy-radius statement. -/
example : CorrectsSingleShotNoisyUpTo steaneDecoder 1 0 := steaneDecoder_singleShot

/-- The success statement. -/
example (e : PauliLabel (Fin 7)) (h : pauliWeight e.1 e.2 ≤ 1) :
    IsStabilizerLabel steaneData
      (residualFromObserved steaneDecoder e (pauliSyndrome steaneData e)) :=
  steaneDecoder_succeeds_on_true_syndrome e h

/-! ## Noise models, gadgets, and space-time budgets -/

/-- The total mass of the independent local noise law is `1`. -/
example (ζ : ℕ) (p : ℝ) :
    ∑ F ∈ (Finset.univ : Finset (Finset (Fin ζ))), steaneNoiseLaw ζ p F = 1 :=
  steaneNoiseLaw_sum_one ζ p

/-- The adversarial fault budget. -/
example (ζ : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    AdversarialFaultBudget (steaneNoiseLaw ζ p) ζ :=
  steaneNoiseLaw_adversarial ζ p hp0 hp1

/-- Ideal correctness of the gadget. -/
example : steaneRoundGadget.IsIdealCorrect := steaneRoundGadget_idealCorrect

/-- Fault tolerance of the gadget at level `1`. -/
example : steaneRoundGadget.IsFaultTolerantAt 1 := steaneRoundGadget_faultTolerant

/-- The cumulative space-time budget. -/
example : cumulativeSpaceTime [steaneRoundGadget] = 21 := steaneCumulativeSpaceTime

/-- The peak-space budget. -/
example : peakSpace [steaneRoundGadget] = 7 := steanePeakSpace

/-- The composed error resource. -/
example (p : ℝ) : composedErrWindow [steaneRoundGadget] 7 1 p = 21 * p ^ 2 :=
  steaneComposedErrWindow p

/-- The composed failure mass. -/
example (p : ℝ) : composedFailureMass [steaneRoundGadget] 1 p = 21 * p ^ 2 :=
  steaneComposedFailureMass p

/-- The concrete fault-tolerant realization. -/
example : FtRealization := steaneFtRealization

end QatlibTests.CodingDecodingCompletionRegression
