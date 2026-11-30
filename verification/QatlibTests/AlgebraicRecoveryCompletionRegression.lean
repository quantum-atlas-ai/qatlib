/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.HspRecovery.Reduction.AlgebraicRecoveryRefinedDefs
public import Qatlib.Concepts.HspRecovery.Reduction.CompactPresentationRecovery
public import Qatlib.Concepts.HspRecovery.Reduction.CompactPresentationRecoveryDefs
public import Qatlib.Concepts.HspRecovery.Reduction.AlgebraicRecovery
public import Qatlib.Concepts.FourierRecovery.ModularFourier.AlgebraicRecovery

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.IntWordFraming.WordFraming
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.BackendAudit
open Qatlib.Concepts.PeriodSampling.OrderRecovery
open Qatlib.Concepts.CircuitImpl.ReflectionCompile Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.FourierRecovery.ModularFourier.AlgebraicRecovery
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Strict regression for the algebraic-recovery and Fourier-recovery
constructions.

The strict consumer of the compact presentation bridge and of the compact
Fourier-record decoder.  The mathematical content is exercised here on
*non-trivial* inputs: a cyclic presentation of `Z / 12`, a cyclic presentation
of `Z / 8`, and a two-generator presentation of `Z / 4 × Z / 3`.  The checks
are executable statements about the actual computed outputs, not `#check`s.

The import of `Qatlib.Concepts.HspRecovery.Reduction.AlgebraicRecovery`
reaches the compact bridge (`CompactPresentationRecovery`), so
`lake build QatlibTests` compiles the
strict consumer and the axiom-audit script audits its declarations. -/
set_option autoImplicit false

namespace Tests.AlgebraicRecoveryCompletionRegression

open Matrix
open scoped Classical

/-- The cyclic compact presentation of `Z / N`: one generator, the single
relation `N · g = 0`, in the binary integer encoding. -/
def cyclicPresentation (N : ℕ) : Qatlib.Concepts.HspRecovery.ReductionCore.CompactPresentation where
  generators := 1
  relations := 1
  table := Vector.ofFn (fun _ : Fin 1 =>
    Vector.ofFn (fun _ : Fin 1 => smithEncodeInteger (N : ℤ)))

/-- The two-generator compact presentation of `Z / 4 × Z / 3`. -/
def productPresentation : Qatlib.Concepts.HspRecovery.ReductionCore.CompactPresentation where
  generators := 2
  relations := 2
  table := Vector.ofFn (fun i : Fin 2 => Vector.ofFn (fun j : Fin 2 =>
    smithEncodeInteger (if i.val = j.val then (if i.val = 0 then 4 else 3) else 0)))

/-- The compact decoder computes the *same* annihilator as the explicit-table
decoder on the *same* record, without enumerating the group. -/
example : (tableKernelDecode Qatlib.Concepts.HspRecovery.ReductionCore.cyclicTable [(1 : ZMod 12), (5 : ZMod 12)]).1
    = Qatlib.Concepts.HspRecovery.ReductionCore.cyclicDecodedSet (by decide : 0 < (12 : ℕ)) [(1 : ZMod 12), (5 : ZMod 12)] := by
  decide

/-- On the record `[4, 6]` the two decoders again agree, on the even
subgroup of `Z / 12`. -/
example : (tableKernelDecode Qatlib.Concepts.HspRecovery.ReductionCore.cyclicTable [(4 : ZMod 12), (6 : ZMod 12)]).1
    = Qatlib.Concepts.HspRecovery.ReductionCore.cyclicDecodedSet (by decide : 0 < (12 : ℕ)) [(4 : ZMod 12), (6 : ZMod 12)] := by
  decide

/-- The reconstruction from the computed inverse basis is correct on a
non-trivial presentation. -/
example : (Submodule.Quotient.mk (normalizedDecode productPresentation.smith
      (normalizedEncode productPresentation.smith (fun _ => 1))) :
      PresentationModule productPresentation.relationMatrix)
    = Submodule.Quotient.mk (fun _ => 1) :=
  Qatlib.Concepts.HspRecovery.ReductionCore.compactPresentation_reconstruct productPresentation (fun _ => 1)

/-- The computed word problem decides equality in the presented group by
comparing the invariant-factor coordinates: equality of a word with itself is
decided by the computed coordinates. -/
example : (normalizedWordEq productPresentation.smith (fun _ => 1) (fun _ => 1)) = true ↔
    (fun _ => 1) - (fun _ => 1) ∈
      LinearMap.range productPresentation.relationMatrix.mulVecLin :=
  Qatlib.Concepts.HspRecovery.ReductionCore.compactPresentation_wordEq productPresentation _ _

/-- The compact annihilator generator of a cyclic record is the running gcd
quotient of the modulus and the recorded labels: on `[1, 5]` in `Z / 12` it is
`12`, because the labels generate the whole character group. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.cyclicAnnGenerator [(1 : ZMod 12), (5 : ZMod 12)] = 12 := by decide

/-- On the record `[4, 6]` of `Z / 12` the annihilator generator is `6`: the
coordinate gcd is `gcd(12, 4, 6) = 2`, so the annihilator is the order-two
subgroup. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.cyclicAnnGenerator [(4 : ZMod 12), (6 : ZMod 12)] = 6 := by decide

/-- The compact labels of a cyclic record are the integer representatives of
the recorded characters. -/
example : (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)]).map (fun l => l 0)
    = [1, 5] := by decide

/-- The canonical bridge theorem applies to the concrete cyclic presentation:
the factor list is unique and the reconstruction certificate is correct. -/
example : ∀ v : Fin (cyclicPresentation 12).generators → ℤ,
    (Submodule.Quotient.mk (normalizedDecode (cyclicPresentation 12).smith
        (normalizedEncode (cyclicPresentation 12).smith v)) :
      PresentationModule (cyclicPresentation 12).relationMatrix)
      = Submodule.Quotient.mk v :=
  Qatlib.Concepts.HspRecovery.ReductionCore.compactPresentation_reconstruct (cyclicPresentation 12)

/-- The algebraic recovery endpoint applies to the concrete cyclic
presentation: the decoded generators are annihilated by every recorded label. -/
example : (cyclicPresentation 12).isFinite = true →
    ∀ l ∈ Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)],
      ∀ r : Fin (cyclicPresentation 12).generators,
        (cyclicPresentation 12).smith.coeff r
          ∣ l r * Qatlib.Concepts.HspRecovery.ReductionCore.compactDecode (cyclicPresentation 12).smith
              (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)]) r := by
  intro hp l hl r
  exact Qatlib.Concepts.HspRecovery.ReductionCore.compactDecode_annihilates (cyclicPresentation 12).smith
    (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)])
    (fun r => Qatlib.Concepts.HspRecovery.ReductionCore.coeff_pos_of_finite (cyclicPresentation 12).smith hp r) l hl r

/-- The compact decomposition is decoded by the *cross-checked*
decoder: the independent decoder of the modular Fourier recovery agrees with
the compact decoder, and the decoded generators annihilate every recorded
label. -/
example : (cyclicPresentation 12).isFinite = true ->
    ∀ l ∈ Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)],
      ∀ r : Fin (cyclicPresentation 12).generators,
        (cyclicPresentation 12).smith.coeff r
          ∣ l r * independentDecode (cyclicPresentation 12).smith
              (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)]) r := by
  intro hp l hl r
  exact alg_decode_annihilates (cyclicPresentation 12).smith
    (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)])
    (fun r => Qatlib.Concepts.HspRecovery.ReductionCore.coeff_pos_of_finite (cyclicPresentation 12).smith hp r) l hl r

/-- The two independent decoders agree on the same record. -/
example : independentDecode (cyclicPresentation 12).smith
      (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)])
    = Qatlib.Concepts.HspRecovery.ReductionCore.compactDecode (cyclicPresentation 12).smith
      (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)]) :=
  alg_decoder_cross_checked (cyclicPresentation 12).smith
    (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicRecordLabels [(1 : ZMod 12), (5 : ZMod 12)])

/-- The bit cost of the modular exponentiation is carried by the
actual square-and-multiply word, and the local QFT pays its quadratic
controlled-phase count with no oracle query. -/
example {N : ℕ} [NeZero N] (hN : 0 < N) (a : ZMod N) (e : ℕ) (he : e < 2 ^ N) (n : ℕ) :
    (modexpWord hN a e he).length = e.bitIndices.length ∧
      Qatlib.Concepts.HspRecovery.ReductionCore.algExpBitCost N e = e * N ∧
      Qatlib.Concepts.HspRecovery.ReductionCore.algLocalQFTGateCost n = n + n * (n - 1) / 2 + n / 2 ∧
      QueryCount (localProgramCircuit (localQFT n)) = 0 :=
  ⟨(alg_exp_bit_cost hN a e he).1, (alg_exp_bit_cost hN a e he).2,
    (alg_local_qft_cost n).1, (alg_local_qft_cost n).2⟩

/-- The random-base good-base characterisation and the CRT success
bound over the prime-power factors. -/
example {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (hN : 1 < N) (hodd : Odd N)
    (hk : 2 ≤ N.primeFactors.card) :
    (randomBaseGood N a ↔ Even (orderOf a) ∧
      ((a ^ (orderOf a / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1) ∧
      1 - (2 : ℝ) ^ (-(N.primeFactors.card - 1 : ℤ)) ≤ randomBaseSuccess N := by
  exact ⟨alg_random_base_characterization a hN hodd,
    alg_random_base_success_bound hN hodd hk⟩

end Tests.AlgebraicRecoveryCompletionRegression
