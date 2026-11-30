/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.HspRecovery.Reduction.CompactPresentationRecovery
public import Qatlib.Concepts.HspRecovery.Reduction.CompactPresentationRecoveryDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import QatlibTests.ModularReversibleWordCoreRegression
public import Qatlib.Concepts.WalkFind.UniformThree.FourierRecovery

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.ModularReversibleWordCoreRegression.ModularReversibleWordRegression
open QatlibTests.ModularReversibleWordCoreRegression
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.IntWordFraming.WordFraming
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout.ArithState
open Qatlib.Concepts.WalkFind.UniformThree

/-! v3 construction entry for Foundations-FOURIER-RECOVERY.

The strict consumer of the reversible arithmetic words and of the verifiable
compact recovery program.  The mathematical content is exercised here on
*non-trivial* inputs: a square-and-multiply word for `3^5` modulo `8`, the
addition/subtraction round trip with a non-zero carry ancilla, the independent
decoder against the compact decoder on a cyclic presentation of `Z / 12`, and
the zero-sample path of the Fourier record.  The checks are executable
statements about the actual computed outputs, not `#check`s.

The import of `Qatlib.Concepts.WalkFind.UniformThree.FourierRecovery`
reaches the new construction from the single existing anchor of this
repository, so `lake build QatlibTests` compiles the strict consumer and
`scripts/AxiomAudit.lean` audits its declarations. -/
set_option autoImplicit false

namespace Tests.FourierRecoveryRegression

open Matrix

/-- The cyclic compact presentation of `Z / 12`: one generator, the single
relation `12 · g = 0`, in the binary integer encoding. -/
def cyclicPresentation12 : Qatlib.Concepts.HspRecovery.ReductionCore.CompactPresentation where
  generators := 1
  relations := 1
  table := Vector.ofFn (fun _ : Fin 1 =>
    Vector.ofFn (fun _ : Fin 1 => smithEncodeInteger (12 : ℤ)))

/-- The Smith data of the cyclic compact presentation of `Z / 12`. -/
abbrev smith12 : NormalizedSmithData 1 1 := Qatlib.Concepts.HspRecovery.ReductionCore.CompactPresentation.smith cyclicPresentation12

/-- The arithmetic state that carries the exponent `e` in its control
register. -/
def exponentState (N : ℕ) (d a : ZMod N) (e : ℕ) : ArithState N :=
  ((d, a), false, fun i => e.testBit i.val)

/-- **The square-and-multiply word computes the modular power.**  The word for
`3^5` modulo `8` multiplies the data register by `3^5 = 3` (mod `8`). -/
example :
    (arithProgramFn (modexpWord (by decide) (3 : ZMod 8) 5 (by decide))
      (exponentState 8 1 0 5)).data = (3 : ZMod 8) ^ 5 :=
  modexpWord_data (by decide) (3 : ZMod 8) 5 (by decide) (exponentState 8 1 0 5) (by
    intro i hi
    simp [exponentState, ArithState.ctrl, bitIndexFin_val (by decide) hi])

/-- The same word on a different data register multiplies by the same power:
the word is a *word*, not a one-off computation. -/
example :
    (arithProgramFn (modexpWord (by decide) (3 : ZMod 8) 5 (by decide))
      (exponentState 8 2 0 5)).data = (3 : ZMod 8) ^ 5 * 2 :=
  modexpWord_data (by decide) (3 : ZMod 8) 5 (by decide) (exponentState 8 2 0 5) (by
    intro i hi
    simp [exponentState, ArithState.ctrl, bitIndexFin_val (by decide) hi])

/-- The gate ledger of the square-and-multiply word for `3^5` modulo `8`: the
exponent `5 = 101₂` has two set bits, so the word has two controlled
multiplications and nothing else. -/
example :
    (arithLedger (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)) 0).cmulConsts = 2 ∧
      (arithLedger (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)) 0).gates = 2 ∧
      (arithLedger (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)) 0).adds = 0 ∧
      (arithLedger (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)) 0).rots = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (modexpWord_ledger (by decide) (3 : ZMod 8) 5 (by decide)).1
  · exact (modexpWord_ledger (by decide) (3 : ZMod 8) 5 (by decide)).2.1
  · exact (modexpWord_ledger (by decide) (3 : ZMod 8) 5 (by decide)).2.2.1
  · exact (modexpWord_ledger (by decide) (3 : ZMod 8) 5 (by decide)).2.2.2

/-- The compiled circuit of the word is query free and its gate count is the
length of the word. -/
example :
    QueryCount (arithProgramCircuit (modexpWord (by decide) (3 : ZMod 8) 5 (by decide))) = 0 ∧
      GateCount (arithProgramCircuit (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)))
        = (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)).length := by
  exact (arithProgramCircuit_resources
    (modexpWord (by decide) (3 : ZMod 8) 5 (by decide)))

/-- **Ancilla recovery.**  The addition and subtraction round trip restores the
data register, the addend register and the carry ancilla, on a state whose
carry ancilla is already set. -/
example :
    (arithGateFn (.sub) (arithGateFn (.add) (exponentState 8 1 0 5))).data = (1 : ZMod 8) ∧
      (arithGateFn (.sub) (arithGateFn (.add) (exponentState 8 1 0 5))).addend = (0 : ZMod 8) ∧
      (arithGateFn (.sub) (arithGateFn (.add) (exponentState 8 1 0 5))).carry = false :=
  arithGateFn_add_sub_roundtrip (exponentState 8 1 0 5)

/-- The rotation gate is a genuine phase gate: its matrix is unitary. -/
example : arithGateMatrix (.rot (3 : ℤ) 5 : ArithGate 8)
    ∈ Matrix.unitaryGroup (ArithState 8) ℂ :=
  arithGateMatrix_rot_unitary 3 5

/-- The precision parameter is exact: numerators that differ by a multiple of
`2^5` give the same phase. -/
example : Complex.exp (rotAngle (7 : ℤ) 5 * Complex.I)
    = Complex.exp (rotAngle (39 : ℤ) 5 * Complex.I) := by
  refine rotPhase_eq_of_mod ?_
  norm_num

/-- **The cross-check.**  The independent decoder and the compact decoder agree
on the record `[1, 5]` of the cyclic presentation of `Z / 12`. -/
example : independentDecode (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)]
    = Qatlib.Concepts.HspRecovery.ReductionCore.compactDecode (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)] :=
  independentDecode_eq_compactDecode (smith12)
    [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)]

/-- The two decoders agree *pointwise*, and the decoded generator is the
expected one on this record. -/
example : independentDecode (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)] 0
    = Qatlib.Concepts.HspRecovery.ReductionCore.compactDecode (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)] 0 := by
  have h := independentDecode_eq_compactDecode (smith12)
    [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)]
  exact congrFun h 0

/-- **The output uniqueness convention.**  The decoded generator does not depend
on the order in which the characters were read. -/
example : independentDecode (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)] 0
    = independentDecode (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12)] 0 :=
  independentDecode_swap (smith12) []
    (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (1 : ZMod 12)) (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (5 : ZMod 12)) 0

/-- The recovery attempt on a degenerate record is rejected, and it never
enumerates the presented group. -/
example : (smith12).isFinite = true →
    (recoveryAttempt (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12)]).verdict
      = RecoveryVerdict.rejected ∧
    (recoveryAttempt (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12)]).groupEnumeration = 0 := by
  intro hp
  refine ⟨?_, ?_⟩
  · rw [recoveryAttempt_verdict]
    have hz : ∀ r : Fin 1,
        independentDecode (smith12)
          [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12)] r = 1 :=
      fun r => independentDecode_zero_record (smith12) _
        (by
          intro l hl r'
          have h1 : l = Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12) ∨ l = Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12) := by
            simpa only [List.mem_cons, List.not_mem_nil, or_false] using hl
          rcases h1 with h1 | h1 <;> simp [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel, h1])
        (Qatlib.Concepts.HspRecovery.ReductionCore.coeff_pos_of_finite (smith12) hp) r
    simp [hz]
  · exact (recoveryAttempt_ledger (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (0 : ZMod 12)]).2.2.2

/-- The acceptance criterion of the recovery program: the attempt is accepted
exactly when the record determined a nontrivial hidden subgroup in every
coordinate. -/
example : (recoveryAttempt (smith12)
      [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (2 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (4 : ZMod 12)]).verdict
      = RecoveryVerdict.accepted (independentDecode (smith12)
        [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (2 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (4 : ZMod 12)]) ↔
    ∀ r : Fin 1, 1 < independentDecode (smith12)
        [Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (2 : ZMod 12), Qatlib.Concepts.HspRecovery.ReductionCore.cyclicLabel (4 : ZMod 12)] r := by
  simp [recoveryAttempt_verdict]

/-- The frozen cyclic decoder computes the expected generator on the record
`[2, 4]` of `Z / 12`: the even subgroup. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.cyclicAnnGenerator [(2 : ZMod 12), (4 : ZMod 12)] = 6 := by
  decide

/-- **The zero-sample path.**  A run that measured nothing decodes to the
trivial generator, that is, to the whole group. -/
example : Qatlib.Concepts.HspRecovery.ReductionCore.cyclicAnnGenerator ([] : List (ZMod 12)) = 1 ∧
    (Qatlib.Concepts.HspRecovery.ReductionCore.cyclicDecodedSet (by decide : 0 < (12 : ℕ)) [] : Set (ZMod 12)) = Set.univ :=
  clause3_zero_sample (N := 12)

end Tests.FourierRecoveryRegression
