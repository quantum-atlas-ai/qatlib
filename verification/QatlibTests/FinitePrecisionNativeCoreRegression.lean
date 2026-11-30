/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionNative

@[expose] public section


namespace QatlibTests.FinitePrecisionNativeCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.ValidatorSemantics
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatTag
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.ReadonlyRepeat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Trace
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCoreDefs.ProbProgram
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeName
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeWord
open Qatlib.Concepts.QueryComplexity.DegreeMethod.RatEnc

/-!
# Strict regression for the native finite-precision layer
(goals `NativeBinaryArithmetic`–`NativeTapeAndReversibleArithmetic`).

The regression consumes the *actual* native construction of
`QAtlaslib.Foundations.Query.FinitePrecisionNative`: the bit-level
ripple-carry addition, the schoolbook multiplication, the real TM2 run of the
fixed adder program, the native name layer with its certified errors, the
precision choice with the same-word accumulated error, the fair-bit output law
and the modular arithmetic of the backend.
-/

set_option autoImplicit false

namespace Tests.FinitePrecisionNativeRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec (Bits binaryValue)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionNative
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionNativeProb
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCoreDefs
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDefs (FairCoinLaw)
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Turing

/-- The native `NativeBinaryArithmetic` endpoint: the bit-level arithmetic of the finite-precision
backend and the real machine run of the fixed TM2 adder program. -/
def NativeBinaryArithmetic : Prop :=
  (∀ (x y : Bits), binaryValue (bitAdd x y) = binaryValue x + binaryValue y) ∧
  (∀ (x y : Bits), (bitAdd x y).length ≤ max x.length y.length + 1) ∧
  (∀ (x y : Bits), binaryValue (bitMul x y) = binaryValue x * binaryValue y) ∧
  (∀ (x y : Bits), binaryValue (bitMul x y) < 2 ^ (x.length + y.length)) ∧
  (∀ (x y : Bits), NativeAddRun x y)

example : NativeBinaryArithmetic := clause1_complete
#print axioms clause1_complete

/-- The native `NativeWordErrorBudget` endpoint: the precision choice, the per-parameter read
budget, the certified errors of the reads, and the same-word accumulated
error of the native backend, including the bridge from the certified
per-parameter errors to the error of the whole word. -/
def NativeWordErrorBudget : Prop :=
  (∀ w : NativeWord,
      precisionChoice w.publicParams = w.publicParams.errUnits + w.publicParams.epsBits + 2) ∧
  (∀ (p : NativeParam) (k : ℕ),
      (p.name.eval k).size ≤ p.name.descBits + 2 * k + 4) ∧
  (∀ w : NativeWord,
      w.publicParams.errUnits * 2 ^ w.publicParams.epsBits
        ≤ 2 ^ (precisionChoice w.publicParams)) ∧
  (∀ (N : NativeName) (k : ℕ), (N.errAt k : ℚ) ≤ 1 / (2 : ℚ) ^ k) ∧
  (∀ (w : NativeWord) (k : ℕ),
      nativeWordErrorActual w k ≤ nativeWordError w k) ∧
  (∀ w : NativeWord,
      nativeWordErrorActual w (precisionChoice w.publicParams)
        ≤ 1 / (2 : ℚ) ^ w.publicParams.epsBits) ∧
  (∀ (w : NativeWord) (k : ℕ) (kd : NativeParamKind),
      nativeKindErrorActual w k kd ≤ nativeWordErrorActual w k)

example : NativeWordErrorBudget := clause2_complete
#print axioms clause2_complete

/-- The native `NativeTapeAndReversibleArithmetic` endpoint: the access capability of the native adder, the
fair coin and the fair-bit output law of the backend, the legal-slot law, the
reversibility of the addition, and the modular arithmetic. -/
def NativeTapeAndReversibleArithmetic : Prop :=
  (∀ (x y : Bits) (k : ℕ), k ≤ max x.length y.length →
      (addCfgAt k x y).stk 0 = x.drop k ∧
      (addCfgAt k x y).stk 1 = y.drop k ∧
      (addCfgAt k x y).stk 2 = (addTurns k ⟨false, x, y, []⟩).os) ∧
  (∃ p : Bool → ℝ, FairCoinLaw p) ∧
  (∀ m : ℕ, ∃ p : (Fin m → Bool) → ℝ, NativeSamplerLaw m p) ∧
  (∀ (m : ℕ) (w : Fin m → Bool), LegalSlot m (binaryValue (List.ofFn w))) ∧
  (∀ (x y : Bits) (c c' : Bool),
      (carryAddAux (max x.length y.length) c x y).1
          = (carryAddAux (max x.length y.length) c' x y).1 ∧
        (carryAddAux (max x.length y.length) c x y).2
          = (carryAddAux (max x.length y.length) c' x y).2 → c = c') ∧
  (∀ (x y : Bits), binaryValue (bitGcd x y) = Nat.gcd (binaryValue x) (binaryValue y)) ∧
  (∀ (x y m : Bits),
      binaryValue (bitModMul x y m) = (binaryValue x * binaryValue y) % binaryValue m) ∧
  (∀ (x e m : Bits),
      binaryValue (bitModPow x e m) = (binaryValue x) ^ (binaryValue e) % binaryValue m)

example : NativeTapeAndReversibleArithmetic := clause3_complete
#print axioms clause3_complete

/-- The native `NativeTapeAndReversibleArithmetic` endpoint at the *program* layer: the post-processing of the
native backend written as actual `ProbProgram`s in the published vocabulary.

* the native access contract is forward only, so the inverse and the
  controlled form of a slot are never reachable;
* the modular-power and greatest-common-divisor post-processing are legal
  control programs whose source-level output is the value the consumer demands;
* the fair-bit sampler is a control program whose output law is the uniform
  law on the `2^m` words of an `m`-bit draw;
* the native bit-level kernels and the published register kernels agree;
* the published access restriction is preserved. -/
def NativeRegisterAccessAgreement : Prop :=
  (∀ (L : ℕ) (g : Fin L → ℕ → ℕ) (s : Fin L),
      (nativeForwardContract L g).supplied s .inverse = false ∧
      (nativeForwardContract L g).supplied s .controlled = false) ∧
  (∀ (a e m : ℕ),
      nativeModPowProgram.LegalFor (nativeModPowContract a e m) ∧
      (runProb (nativeModPowContract a e m) nativeModPowProgram []).out = [a ^ e % m]) ∧
  (∀ (x y : ℕ),
      nativeGcdProgram.LegalFor (nativeGcdContract x y) ∧
      (runProb (nativeGcdContract x y) nativeGcdProgram []).out = [Nat.gcd x y]) ∧
  (∀ (m : ℕ) (c : AccessContract 1) (ω : List ℕ),
      ProbLaw c (nativeSamplerProgram m) ω =
        if ∃ r : Fin m → Bool, nativeSamplerOut m r = ω
        then (1 : ℝ) / 2 ^ m
        else 0) ∧
  (∀ (a e m : ℕ),
      binaryValue (bitModPow (natToBits a) (natToBits e) (natToBits m))
        = (arithSem .modexp [a, e, m, 0]).getD 3 0) ∧
  AccessRestrictionPreserved

example : NativeRegisterAccessAgreement := clause3_program_complete
#print axioms clause3_program_complete

/-! ### Non-trivial consumption on concrete operands -/

-- 7 + 5 = 12 on little-endian words: the ripple-carry addition is exact.
example : binaryValue (bitAdd [true, true, true] [true, false, true]) = 12 := by decide

-- The result word of that addition is little-endian 12 = 0b1100.
example : bitAdd [true, true, true] [true, false, true] = [false, false, true, true] := by
  decide

-- 7 * 5 = 35: the schoolbook multiplication is exact.
example : binaryValue (bitMul [true, true, true] [true, false, true]) = 35 := by decide

-- The size account of the addition: the result has at most one bit more than
-- the longer operand.
example : (bitAdd [true, true, true] [true, false, true]).length ≤ 4 := by decide

-- The product of a 3-bit and a 3-bit word fits in 6 bits.
example : binaryValue (bitMul [true, true, true] [true, false, true]) < 2 ^ 6 := by decide

/-- A real run of the fixed TM2 adder program on concrete operands: the
machine halts, and the result stack carries the little-endian sum. -/
theorem native_run_concrete :
    ∃ (cfg : TM2.Cfg (fun _ : Fin 3 => Bool) AddLabel AddVar) (ticks : ℕ),
      stackRun addProgram ticks (addStart [true, true, true] [true, false, true]) = some cfg ∧
      cfg.l = none ∧
      binaryValue (List.reverse (cfg.stk 2)) = 12 := by
  obtain ⟨cfg, ticks, hrun, hl, hval, -, -⟩ :=
    native_add_run [true, true, true] [true, false, true]
  exact ⟨cfg, ticks, hrun, hl, hval⟩

#print axioms native_run_concrete

/-- The native precision choice on a concrete compiled word: the working
precision is determined by the public parameters and the accumulated error
units of the word fit in the requested budget. -/
example : ∀ (w : NativeWord),
    w.publicParams.errUnits * 2 ^ w.publicParams.epsBits
      ≤ 2 ^ (precisionChoice w.publicParams) := nativeWordErrorUnits_bound

#print axioms nativeWordErrorUnits_bound

/-! ### The native name layer: a concrete read with a certified error -/

/-- The name of `1/5` read at precision `3`: the certified error of the
read is `2^(-3)`. -/
theorem rounded_name_concrete :
    (NativeName.rounded (1 / 5) (by norm_num)).errAt 3 = 1 / 8 := by
  rfl

#print axioms rounded_name_concrete

/-- The size account of the concrete read: the encoding of the value read at
precision `3` fits the budget of the name. -/
theorem rounded_name_size_concrete :
    ((NativeName.rounded (1 / 5) (by norm_num)).eval 3).size
      ≤ (NativeName.rounded (1 / 5) (by norm_num)).descBits + 2 * 3 + 4 :=
  (NativeName.rounded (1 / 5) (by norm_num)).sizeSpec 3

#print axioms rounded_name_size_concrete

/-- The concrete read of `1/5` at precision `3`: the fixed-point encoding of
the value is `1/8`, an approximation of `1/5` with the certified error `2^(-3)`. -/
example : ((NativeName.rounded (1 / 5) (by norm_num)).eval 3).toRat = 1 / 8 := by
  norm_num [NativeName.rounded, RatEnc.fixed_toRat]

/-- The concrete off-grid phase word: the phase fraction `1/5` is not a grid
point of a three-bit phase register, and at the working precision the
same-word accumulated error is inside the requested error budget. -/
theorem off_grid_word_concrete :
    OffGrid (1 / 5) 3 ∧
    nativeWordErrorActual offGridQpeWord (precisionChoice offGridQpeWord.publicParams)
      ≤ 1 / 2 ^ 3 := by
  refine ⟨offGrid_one_five, offGridQpeWord_budget⟩

#print axioms off_grid_word_concrete

/-! ### The native modular arithmetic on concrete operands -/

-- The GCD of 12 and 18 is 6.
example : binaryValue (bitGcd [false, false, true, true] [false, true, false, false, true]) = 6 := by
  rw [bitGcd_value]
  norm_num [binaryValue_cons', bitNat]

-- The modular multiplication 12 * 18 mod 7 = 6.
example :
    binaryValue (bitModMul [false, false, true, true] [false, true, false, false, true]
      [true, true, true]) = 6 := by
  rw [bitModMul_value]
  norm_num [binaryValue_cons', bitNat]

-- The modular exponentiation 2^10 mod 1000 = 24.
example :
    binaryValue (bitModPow [false, true] [false, true, false, true]
      [false, false, false, true, false, true, true, true, true, true]) = 24 := by
  rw [bitModPow_value]
  norm_num [binaryValue_cons', bitNat]

/-- The size account of the modular multiplication: the reduced product fits
in the width of the modulus. -/
theorem mod_mul_size_concrete :
    binaryValue (bitModMul [false, false, true, true] [false, true, false, false, true]
      [true, true, true]) < 2 ^ 3 := by
  have h := bitModMul_size [false, false, true, true] [false, true, false, false, true]
    [true, true, true] (by decide)
  exact h

#print axioms mod_mul_size_concrete

/-! ### The fair-bit output law and the legal slot -/

/-- The output law of a three-bit draw of the native backend: uniform over
the eight words. -/
theorem sampler_law_concrete :
    ∃ p : (Fin 3 → Bool) → ℝ, NativeSamplerLaw 3 p := native_sampler_law 3

#print axioms sampler_law_concrete

/-- A concrete draw of the backend lands in a legal three-bit slot. -/
example : LegalSlot 3 (binaryValue (List.ofFn (fun _ : Fin 3 => true))) := by
  unfold LegalSlot
  decide

/-! ### The program layer: concrete consumers of the native control programs -/

/-- The native modular-power control program on the concrete input
`2 ^ 10 mod 1000`: the program is legal for its contract, it draws no fair
coin, and it emits exactly `24`. -/
theorem modpow_program_concrete :
    nativeModPowProgram.LegalFor (nativeModPowContract 2 10 1000) ∧
    (runProb (nativeModPowContract 2 10 1000) nativeModPowProgram []).out = [24] ∧
    nativeModPowProgram.coins = 0 := by
  refine ⟨nativeModPowProgram_legal 2 10 1000, ?_, nativeModPowProgram_coins 2 10 1000⟩
  rw [nativeModPowProgram_out]
  decide

#print axioms modpow_program_concrete

/-- The native greatest-common-divisor control program on the concrete input
`gcd 12 18`: the program is legal for its contract and it emits exactly `6`. -/
theorem gcd_program_concrete :
    nativeGcdProgram.LegalFor (nativeGcdContract 12 18) ∧
    (runProb (nativeGcdContract 12 18) nativeGcdProgram []).out = [6] := by
  refine ⟨nativeGcdProgram_legal 12 18, ?_⟩
  rw [nativeGcdProgram_out]
  decide

#print axioms gcd_program_concrete

/-- The compiled native program and the native bit-level kernel agree on the
concrete input: the value the program emits is the value the bit-level modular
exponentiation computes. -/
example :
    (runProb (nativeModPowContract 2 10 1000) nativeModPowProgram []).out
      = [binaryValue (bitModPow (natToBits 2) (natToBits 10) (natToBits 1000))] :=
  native_modpow_program_matches_kernel 2 10 1000

/-- The fair-bit sampler as an actual control program: a three-bit draw emits
exactly the three bits of the coin record. -/
example :
    (runProb (nativeForwardContract 1 (fun _ _ => 0)) (nativeSamplerProgram 3)
      [true, false, true]).out = [1, 0, 1] := by
  simp [nativeSamplerProgram_out]

#print axioms nativeSamplerProgram_out

/-- The published output law of the native sampler on a concrete three-bit draw:
the law is `1/8` on the drawn word and `0` on a stream that is not a word of
the draw. -/
theorem sampler_prob_law_concrete :
    ProbLaw (nativeForwardContract 1 (fun _ _ => 0)) (nativeSamplerProgram 3) [1, 0, 1]
        = (1 : ℝ) / 8 ∧
      ProbLaw (nativeForwardContract 1 (fun _ _ => 0)) (nativeSamplerProgram 3) [1, 0]
        = 0 := by
  constructor
  · rw [nativeSamplerProgram_probLaw]
    have hex : ∃ r : Fin 3 → Bool, nativeSamplerOut 3 r = [1, 0, 1] := by
      refine ⟨fun i => match i.val with | 0 => true | 1 => false | _ => true, ?_⟩
      decide
    rw [ite_eq_left hex]
    norm_num
  · rw [nativeSamplerProgram_probLaw]
    have hne : ¬ ∃ r : Fin 3 → Bool, nativeSamplerOut 3 r = [1, 0] := by
      intro hex
      obtain ⟨r, hr⟩ := hex
      have hlen : (nativeSamplerOut 3 r).length = 3 := by
        simp [nativeSamplerOut]
      rw [hr] at hlen
      simp at hlen
    rw [ite_eq_right hne]

#print axioms sampler_prob_law_concrete

/-- The access restriction of the native backend: the published obligation that
every oracle instruction of a legal program uses a form that its well-formed
contract supplies, and every supplied form carries an implementation. -/
example : AccessRestrictionPreserved := native_access_restriction_preserved

#print axioms native_access_restriction_preserved

/-- The native access contract is forward only on a concrete slot: neither the
inverse nor the controlled form of the slot is paid for, and neither carries an
implementation. -/
example :
    (nativeForwardContract 1 (fun _ _ => 0)).supplied 0 .inverse = false ∧
    (nativeForwardContract 1 (fun _ _ => 0)).supplied 0 .controlled = false ∧
    (nativeForwardContract 1 (fun _ _ => 0)).impl 0 .inverse = none ∧
    (nativeForwardContract 1 (fun _ _ => 0)).impl 0 .controlled = none := by
  refine ⟨nativeForwardContract_inverse_not_supplied 1 (fun _ _ => 0) 0,
    nativeForwardContract_controlled_not_supplied 1 (fun _ _ => 0) 0,
    nativeForwardContract_inverse_not_supplied_impl 1 (fun _ _ => 0) 0,
    nativeForwardContract_controlled_not_supplied_impl 1 (fun _ _ => 0) 0⟩

/-! ### The four numerical kinds and the rational LCU consumer -/

/-- The native backend carries exactly the four published numerical kinds: the
translation into the published vocabulary is injective and surjective. -/
example :
    Function.Injective nativeParamKind ∧ Function.Surjective nativeParamKind :=
  ⟨nativeParamKind_injective, nativeParamKind_surjective⟩

#print axioms nativeParamKind_injective

/-- The concrete rational LCU consumer: the working precision is determined by
the public parameters of the word, the same-word accumulated error at that
precision is inside the requested error budget, and the read cost of the word
pays for every one of its inputs. -/
theorem lcu_consumer_concrete :
    precisionChoice lcuConsumerWord.publicParams = 4 + 3 + 2 ∧
    nativeWordErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams)
      ≤ 1 / 2 ^ 3 ∧
    nativeReadCost lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams)
      = 8 * (precisionChoice lcuConsumerWord.publicParams) + 41 := by
  refine ⟨lcuConsumerWord_precision, lcuConsumerWord_budget, lcuConsumerWord_readCost⟩

#print axioms lcu_consumer_concrete

/-- The positivity premise of the native backend is explicit: a parameter that
declares a margin of `g` bits is read within `2^(-g)` of its true value at every
precision at least `g`. -/
example : ∀ (p : NativeParam) (k : ℕ), p.marginBits ≤ k →
    (p.name.errAt k : ℚ) ≤ 1 / (2 : ℚ) ^ p.marginBits :=
  native_margin_explicit

#print axioms native_margin_explicit

/-- The spectral gap of the concrete LCU consumer is read within its declared
margin of four bits, and the declared margin of the word is a public parameter. -/
example :
    nativeMarginBits lcuConsumerWord = 4 ∧
    (nativeGapError lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams) : ℚ)
      ≤ 1 / (2 : ℚ) ^ 4 :=
  lcuConsumerWord_gap

#print axioms lcuConsumerWord_gap

/-- Each kind of parameter of the concrete LCU consumer contributes an error
that is bounded by the error of the whole word. -/
example :
    nativeKindErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams) .phase
        ≤ nativeWordErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams) ∧
      nativeKindErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams)
          .prepareCoeff
        ≤ nativeWordErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams) ∧
      nativeKindErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams)
          .spectralGap
        ≤ nativeWordErrorActual lcuConsumerWord (precisionChoice lcuConsumerWord.publicParams) :=
  lcuConsumerWord_kinds

#print axioms lcuConsumerWord_kinds

end Tests.FinitePrecisionNativeRegression

end QatlibTests.FinitePrecisionNativeCoreRegression
