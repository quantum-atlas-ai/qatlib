/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import QatlibTests.FinitePrecisionNativeCoreRegression
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionEffective
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionRefined
public import QatlibTests.FinitePrecisionBridgeRegression
public import QatlibTests.FinitePrecisionCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.FinitePrecisionNativeCoreRegression.Tests.FinitePrecisionNativeRegression
open QatlibTests.FinitePrecisionNativeCoreRegression
open QatlibTests.FinitePrecisionBridgeRegression.Qatlib.Stage.FinitePrecision.Regression
open QatlibTests.FinitePrecisionBridgeRegression
open QatlibTests.FinitePrecisionCoreRegression.Qatlib.Stage.FinitePrecision.Division.Regression
open QatlibTests.FinitePrecisionCoreRegression
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.PairZip
open Qatlib.Foundations.IntervalArith.IntervalOps
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCoreDefs

/-!
Strict consumers of the effective finite-precision layer.

The consumers below check the *actual* statements of the new layer: the native
binary multiplication machine, the value law of its accumulator, the certified
read of a finite name code and the complete word whose error account covers
every slot.  The axiom audits below are the strict gate of this regression.
-/
set_option autoImplicit false

open Qatlib.Concepts.BitWordCompiler.CanonicalCodec (Bits binaryValue)
open Qatlib.Foundations.IntervalArith.IntervalOps (Interval rounded)

namespace Tests.FinitePrecisionEffectiveNextRegression

/-! ### The native binary multiplication machine -/

#print axioms mulProgram_sweep
#print axioms mulProgram_value
#print axioms mulAcc_value
#print axioms mulProgram_round
#print axioms completeWord_zip_length
#print axioms NameCode.read_certified

/-- The machine multiplies its operands: the value of the accumulator after
the sweep is the product of the two operands. -/
example (x y : Bits) :
    binaryValue (mulAcc x y y.length) = binaryValue x * binaryValue y :=
  mulProgram_value x y

/-- A concrete instance of the machine: the operands three and five. -/
def three : Bits := [true, true]
def five : Bits := [true, false, true]

example : binaryValue three = 3 := by decide

example : binaryValue five = 5 := by decide

example : binaryValue (mulAcc three five five.length) = 15 := by
  rw [mulProgram_value]
  decide

/-! ### The finite-code name layer -/

/-- A finite name code is read with a certified coordinate error, and the read
is charged by the size of the code. -/
example (c : NameCode) (q : ℚ) (h : c.Faithful q) :
    |c.decode - q| ≤ 1 / (2 : ℚ) ^ c.prec ∧ c.size = c.num.length + c.den.length + c.prec :=
  (NameCode.read_certified c q h).2

/-- The decoded value of a code is the rational it describes. -/
example (c : NameCode) :
    c.decode = (binaryValue c.num : ℚ) / (binaryValue c.den : ℚ) := by
  simp [NameCode.decode]

/-! ### The complete word -/

/-- The error account of a complete word covers every slot of the word. -/
example (w : CompleteWord) :
    (w.slots.zip w.amp).length = w.slots.length :=
  completeWord_zip_length w

/-- The account of a word of the published vocabulary whose amplification list
is shorter drops the slots that have no amplification factor. -/
example (w : NativeWord) (h : w.amp.length < w.slots.length) :
    (w.slots.zip w.amp).length = w.amp.length :=
  nativeWord_zip_truncates w h

/-! ### The native certified division and the certified square root -/

#print axioms nativeDiv_certified
#print axioms nativeDiv_rejects_zero
#print axioms nativeDiv_rejects_negative
#print axioms nativeSqrt_certified
#print axioms nativeDiv_rounding_account

/-- The native certified division computes a certified interval that contains
the quotient of the two values, under the explicit gap premise.

The gap premise is a checkable condition on the finite data of the encoding:
the certified interval of the denominator is bounded away from zero. -/
example : ∃ c, nativeDiv (RatEnc.ofNat 1) (RatEnc.ofNat 2) (1 / 2) 4 = some c ∧
    Qatlib.Foundations.IntervalArith.IntervalOps.Contains c
      ((RatEnc.ofNat 1).toRat / (RatEnc.ofNat 2).toRat : ℝ) := by
  obtain ⟨c, hc, -, -, hcont, -⟩ :=
    nativeDiv_certified (RatEnc.ofNat 1) (RatEnc.ofNat 2) (1 / 2) 4 (by norm_num)
      (by norm_num [nativeInterval, Qatlib.Foundations.IntervalArith.IntervalOps.rounded, Qatlib.Foundations.IntervalArith.IntervalOps.roundDown,
        RatEnc.toRat, RatEnc.ofNat, Rat.num_div_den])
  exact ⟨c, hc, hcont⟩

/-- The native certified division rejects a zero denominator: it computes
nothing instead of dividing by zero. -/
example : nativeDiv (RatEnc.ofNat 1) (RatEnc.ofNat 0) (1 / 2) 4 = none :=
  nativeDiv_rejects_zero (RatEnc.ofNat 1) (RatEnc.ofNat 0) rfl (1 / 2) 4

/-- The native certified division rejects a negative denominator. -/
example : nativeDiv (RatEnc.ofNat 1) (RatEnc.mk (-1) 1 (by norm_num)) (1 / 2) 4 = none := by
  refine nativeDiv_rejects_negative (RatEnc.ofNat 1) (RatEnc.mk (-1) 1 (by norm_num)) ?_ (1 / 2) 4
  simp [RatEnc.toRat]

/-- The native certified square root brackets the square root of the value of
the encoding, with the width charged against the reading precision. -/
example : nativeSqrt (RatEnc.ofNat 2) 2 4 = some (sqrtBracket (RatEnc.ofNat 2).toRat 2 4) ∧
    Qatlib.Foundations.IntervalArith.IntervalOps.Valid (sqrtBracket (RatEnc.ofNat 2).toRat 2 4) ∧
    ((sqrtBracket (RatEnc.ofNat 2).toRat 2 4).lo : ℝ) ≤ Real.sqrt (RatEnc.ofNat 2).toReal ∧
    Real.sqrt (RatEnc.ofNat 2).toReal ≤ ((sqrtBracket (RatEnc.ofNat 2).toRat 2 4).hi : ℝ) ∧
    (sqrtBracket (RatEnc.ofNat 2).toRat 2 4).hi - (sqrtBracket (RatEnc.ofNat 2).toRat 2 4).lo
      = 2 / (2 : ℚ) ^ 4 :=
  nativeSqrt_certified (RatEnc.ofNat 2) 2 4 (by norm_num)
    (by norm_num [RatEnc.toRat, RatEnc.ofNat]) (by norm_num [RatEnc.toRat, RatEnc.ofNat])

/-! ### The telescoping error of the consumer chain -/

#print axioms param_read_certified
#print axioms slot_error_bound
#print axioms completeWord_telescope

/-- The certified read of a parameter is within the certified error of the
value the parameter denotes. -/
example (p : NativeParam) (k : ℕ) :
    |(p.name.eval k).toReal - p.name.value| ≤ p.name.errReal k :=
  param_read_certified p k

/-- The telescoping bound of the consumer chain of a complete word: the
accumulated error of the chain is at most the same-word accumulated error of
the word. -/
example (w : CompleteWord) (k : ℕ)
    (hread : ∀ p ∈ wordParams w, |(p.name.eval k).toReal| ≤ 1)
    (hideal : ∀ p ∈ wordParams w, |p.name.value| ≤ 1)
    (hamp : ∀ a ∈ w.amp, 1 ≤ a) :
    |completeWordReadProduct w k - completeWordIdealProduct w|
      ≤ (completeWordErrorActual w k : ℝ) :=
  completeWord_telescope w k hread hideal hamp

/-! ### The off-grid QPE phase and the rational LCU consumer -/

#print axioms offGridQpe_grid_distance
#print axioms offGridQpe_precision_dominates
#print axioms lcuConsumer_two_coefficients
#print axioms lcuConsumer_complete_account
#print axioms lcuConsumer_complete_budget
#print axioms nativeWord_account_undercounts

/-- The off-grid phase `1/5` of the QPE consumer is at distance `1/20` from
every point of its three-bit phase grid: the phase cannot be written on the
grid of the register. -/
example : ∀ i : Fin 8, |(1 / 5 : ℚ) - (i.val : ℚ) / 2 ^ 3| ≥ 1 / 20 :=
  offGridQpe_grid_distance

/-- The working precision chosen by the backend from the public parameters of
the QPE word dominates the distance from the off-grid phase to the phase
grid. -/
example : 1 / (2 : ℚ) ^ precisionChoice offGridQpeWord.publicParams ≤ 1 / 20 :=
  offGridQpe_precision_dominates

/-- The rational LCU consumer mixes two non-equal `PREPARE` coefficients,
`1/3` and `1/5`. -/
example : (lcuConsumerWord.slots[1]?).map (fun s => List.map (fun p => p.name.value) s)
      = some [(1 / 3 : ℝ), (1 / 5 : ℝ)] :=
  lcuConsumer_two_coefficients

/-- The two `PREPARE` coefficients of the rational LCU consumer are
distinct. -/
example : (1 / 3 : ℝ) ≠ (1 / 5 : ℝ) :=
  lcuConsumer_coefficients_distinct

/-- The complete word of the rational LCU consumer covers every slot of the
consumer, and its account is the account of the published word. -/
example (k : ℕ) :
    ∃ cw : CompleteWord,
      cw.slots = lcuConsumerWord.slots ∧ cw.amp = lcuConsumerWord.amp ∧
        completeWordErrorActual cw k = nativeWordErrorActual lcuConsumerWord k :=
  lcuConsumer_complete_account k (by decide)

/-- The complete word of the rational LCU consumer is inside the requested
error budget at the working precision. -/
example :
    ∃ cw : CompleteWord,
      cw.slots = lcuConsumerWord.slots ∧ cw.amp = lcuConsumerWord.amp ∧
        completeWordErrorActual cw (precisionChoice lcuConsumerWord.publicParams) ≤ 1 / (2 : ℚ) ^ 3 :=
  lcuConsumer_complete_budget (by decide)

/-- The published pairing undercounts the accumulated error of a word whose
amplification list is shorter than its slot list: the error of the dropped
slot is lost.  The complete word cannot lose it. -/
example (k : ℕ) :
    nativeWordErrorActual droppedSlotWord k = 1 / (2 : ℚ) ^ k ∧
      completeWordErrorActual (completeWordOf droppedSlotWord [1, 1] (by rfl)) k
        = 2 / (2 : ℚ) ^ k :=
  nativeWord_account_undercounts k

end Tests.FinitePrecisionEffectiveNextRegression

/-! ## The strict consumer of the next finite-precision layer -/


/-- **The input boundary is a boundary.** -/
theorem next_input_boundary : FiniteInputBoundary := input_boundary_is_finite

/-- **The premises are explicit.** -/
theorem next_premises_explicit : PremisesExplicit := premises_are_explicit

/-- **The reading cost is charged.** -/
theorem next_reading_cost : InputReadCostCharged := reading_cost_is_charged

/-- **The native arithmetic is exact on the represented values.** -/
theorem next_fixed_add (x y : List Bool) :
    binaryValue (bitAdd x y) = binaryValue x + binaryValue y :=
  fixed_add_value x y

/-- **The native multiplication is exact on the represented values.** -/
theorem next_fixed_mul (x y : List Bool) :
    binaryValue (bitMul x y) = binaryValue x * binaryValue y :=
  fixed_mul_value x y

/-- **The rounding bound of a fixed-point input.** -/
theorem next_rounding_bound (f : FixedPoint) :
    (binaryValue f.bits : ℚ) < 2 ^ f.bits.length :=
  fixed_point_truncation_bound f
