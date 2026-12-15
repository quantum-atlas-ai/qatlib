/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.InstrumentCore.PatternCompile.UniversalGraphDefs

@[expose] public section

/-!
# Known-unitary graph universality contract

This module defines `UniversalKnownUnitaryGraph`, the specification for compiling any unitary on
at least one qubit into a legal graph measurement pattern. The specification records explicit
size bounds, branch identities with an arbitrary reference system, raw-leaf resource bounds, and
correctness of the final decoded readout.

The contract packages the universality requirements of measurement-based quantum computation
[RaussendorfBriegel2000] for use by its separate proof module.

## Main definitions

* `UniversalKnownUnitaryGraph`: bounded graph compilation and readout correctness for known
  unitaries.

## References

* [Raussendorf and Briegel, 2000][RaussendorfBriegel2000]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Concepts.ClusterPatterns.PauliNetwork
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
set_option autoImplicit false
namespace Qatlib.Concepts.InstrumentCore.PatternCompile
open Matrix Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open scoped Classical BigOperators ComplexOrder Kronecker

/-- The assertion that every unitary on at least one qubit has a legal graph compilation with
the stated size and resource bounds, corrected and raw reference-branch identities, and
exact decoded-readout probabilities [RaussendorfBriegel2000]. -/
def UniversalKnownUnitaryGraph : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (U : Matrix (Reg n) (Reg n) ℂ),
    U ∈ Matrix.unitaryGroup (Reg n) ℂ →
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧
      gs.length ≤ 768*(n+1)^3*4^n ∧ mbqcLogicalMatrix gs=relabelGate (bitVecEquiv n) U ∧
      (mbqcCompiledWord gs).length ≤ 4*(768*(n+1)^3*4^n) ∧
      graphWireCount (mbqcGraphWord gs) ≤ 4*(768*(n+1)^3*4^n) ∧
      networkLegal (List.ofFn (mbqcGraphWord gs)) ∧
      (∀ (h : GraphHistory (mbqcGraphWord gs)) (R : ℕ)
        (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ),
        graphActualReference true (mbqcGraphWord gs) h R X=
          (1/2 : ℂ)^(graphWireCount (mbqcGraphWord gs)) •
            (TensorGate (relabelGate (bitVecEquiv n) U) (1 : Operator R)*X*
              (TensorGate (relabelGate (bitVecEquiv n) U) (1 : Operator R))ᴴ) ∧
        mbqcRawReference (mbqcGraphWord gs) h R X=
          (1/2 : ℂ)^(graphWireCount (mbqcGraphWord gs)) •
            (TensorGate (pauliFrameGate n (graphFinalFrame (mbqcGraphWord gs) h)*
              relabelGate (bitVecEquiv n) U) (1 : Operator R)*X*
              (TensorGate (pauliFrameGate n (graphFinalFrame (mbqcGraphWord gs) h)*
                relabelGate (bitVecEquiv n) U) (1 : Operator R))ᴴ)) ∧
      (∀ h : GraphHistory (mbqcGraphWord gs),
        (mbqcRawLeaf (mbqcGraphWord gs) h).accepted=true ∧
        (mbqcRawLeaf (mbqcGraphWord gs) h).queries=0 ∧
        (mbqcRawLeaf (mbqcGraphWord gs) h).gates ≤ 16*(768*(n+1)^3*4^n) ∧
        (mbqcRawLeaf (mbqcGraphWord gs) h).measurements ≤ 4*(768*(n+1)^3*4^n) ∧
        (graphMessage (mbqcGraphWord gs) h).length ≤ 4*(768*(n+1)^3*4^n)) ∧
      (∀ (E : Finset (Fin (2^n))) (h : GraphHistory (mbqcGraphWord gs)) (y : Fin (2^n)),
        (mbqcReadoutLeaf (mbqcGraphWord gs) E h y).queries=0 ∧
        (mbqcReadoutLeaf (mbqcGraphWord gs) E h y).gates ≤ 16*(768*(n+1)^3*4^n) ∧
        (mbqcReadoutLeaf (mbqcGraphWord gs) E h y).measurements ≤ 4*(768*(n+1)^3*4^n)+1) ∧
      ∀ (ρ : Operator (2^n)), IsDensityOperator ρ → ∀ E : Finset (Fin (2^n)),
        mbqcReadoutAcceptance (mbqcGraphWord gs) E ρ=
          mbqcDensityEvent (relabelGate (bitVecEquiv n) U*ρ*(relabelGate (bitVecEquiv n) U)ᴴ) E

end Qatlib.Concepts.InstrumentCore.PatternCompile
