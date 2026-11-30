/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionBase

@[expose] public section


namespace QatlibTests.FinitePrecisionCoreRegression
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.GuardedCounter
open Qatlib.Foundations.IntervalArith.IntervalOps
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionBase
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionMachine
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionParsing
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionPreparation
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeName
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WordRat

/-! # Consumers for the uniform rational quotient machine, signs, the zero boundary, and representation growth -/

namespace Qatlib.Stage.FinitePrecision.Division.Regression

open Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec (Bits Runs binaryValue)
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
def half : WordRat := ⟨false,[true],[false,true],by decide +kernel⟩
def threeFifths : WordRat := ⟨false,[true,true],[true,false,true],by decide +kernel⟩
def third : WordRat := ⟨false,[true],[true,true],by decide +kernel⟩
def fifth : WordRat := ⟨false,[true],[true,false,true],by decide +kernel⟩
def negativeHalf : WordRat := { half with negative := true }
def negativeThreeFifths : WordRat := { threeFifths with negative := true }
def zero : WordRat := ⟨true,[false,false],[true,false],by decide +kernel⟩
def paddedHalf : WordRat := ⟨false,[true,false,false],[false,true,false],by decide +kernel⟩

/-- The actual slots of the original LCU consumer are exactly the two coefficients read by the division backend below. -/
example : (Qatlib.Concepts.QueryComplexity.DegreeMethod.lcuConsumerWord.slots[1]?).map
    (fun s => List.map (fun p => p.name.value) s) =
      some [(third.toRat : ℝ),(fifth.toRat : ℝ)] := by
  rw [show third.toRat = 1/3 from by decide +kernel,
    show fifth.toRat = 1/5 from by decide +kernel]
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    Qatlib.Concepts.QueryComplexity.DegreeMethod.lcuConsumer_two_coefficients

/-- Verifies the `zero_padding_value` regression under its original hypotheses. -/
theorem zero_padding_value (k : ℕ) : binaryValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,Qatlib.Concepts.QueryComplexity.DegreeMethod.binaryValue_cons',
      Qatlib.Concepts.QueryComplexity.DegreeMethod.bitNat,ih]

def growingHalf (k : ℕ) : WordRat :=
  ⟨false,true::List.replicate k false,false::true::List.replicate k false,by
    simp [Qatlib.Concepts.QueryComplexity.DegreeMethod.binaryValue_cons',
      Qatlib.Concepts.QueryComplexity.DegreeMethod.bitNat,zero_padding_value]⟩

example : (quotient half threeFifths (by decide +kernel)).toRat = 5/6 := by decide +kernel
example : (quotient negativeHalf threeFifths (by decide +kernel)).toRat = -5/6 := by decide +kernel
example : (quotient negativeHalf negativeThreeFifths (by decide +kernel)).toRat = 5/6 := by decide +kernel
example : (quotient zero threeFifths (by decide +kernel)).toRat = 0 := by decide +kernel
example : (quotient paddedHalf threeFifths (by decide +kernel)).toRat = 5/6 := by decide +kernel

/-- The actual source program includes the read-in, the checks, two calls, the result cleanup, and the write-out. -/
example : stackRun Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.program (successSteps half.numerator half.denominator
      threeFifths.numerator threeFifths.denominator)
    (TM2.init (Sum.inr (4 : Fin 5) : Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Slot)
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input half.negative threeFifths.negative half.numerator half.denominator
        threeFifths.numerator threeFifths.denominator).reverse) =
    some ⟨none,Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Local.init,Function.update (fun _ => []) (Sum.inr (1 : Fin 5) : Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Slot)
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.output half.negative threeFifths.negative
        (quotient half threeFifths (by decide +kernel)).numerator
        (quotient half threeFifths (by decide +kernel)).denominator).reverse⟩ :=
  raw_success _ _ _ _ _ _ half.positive (by decide +kernel) threeFifths.positive

/-- When the divisor numerator is zero or the representation denominator is zero, the stack is actually cleared and a rejection bit is written out. -/
example : stackRun Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.program (rejectSteps [true] [false,true] [] [true])
    (TM2.init (Sum.inr (4 : Fin 5) : Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Slot) (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input false true [true] [false,true] [] [true]).reverse) =
    some ⟨none,Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Local.init,Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionReader.store emptyWork [] [false] [] [] []⟩ :=
  zero_divisor_rejected _ _ _ _ _

example : stackRun Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.program (rejectSteps [true] [false,false] [true] [true])
    (TM2.init (Sum.inr (4 : Fin 5) : Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Slot) (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input false false [true] [false,false] [true] [true]).reverse) =
    some ⟨none,Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.Local.init,Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionReader.store emptyWork [] [false] [] [] []⟩ := by
  apply reject_run
  decide +kernel

/-- The same fixed machine covers the ordinary case, the negative sign, the zero numerator, and the leading-zero representation at once. -/
example : ∃ (q : ℕ) (M : TM0.Machine (Option Bool) (Fin (q+1))) (C : ℕ), 0<C ∧
    ∀ a ∈ [half,negativeHalf,zero,paddedHalf],
      Runs M (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input a.negative threeFifths.negative a.numerator a.denominator
        threeFifths.numerator threeFifths.denominator)
        (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.output a.negative threeFifths.negative
          (quotient a threeFifths (by decide +kernel)).numerator
          (quotient a threeFifths (by decide +kernel)).denominator)
        (C*(size a.numerator a.denominator threeFifths.numerator threeFifths.denominator)^4)
        (C*(size a.numerator a.denominator threeFifths.numerator threeFifths.denominator)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCore.exists_rational_quotient_machine_with_size_bounds
  exact ⟨q,M,C,hC,fun a _ => (hM a threeFifths (by decide +kernel)).1⟩

/-- The ratio needed for the two PREPARE coefficients 1/3 and 1/5; the actual quotient is 5/3. -/
example : ∃ (q : ℕ) (M : TM0.Machine (Option Bool) (Fin (q+1))) (C : ℕ), 0<C ∧
    Runs M (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input false false third.numerator third.denominator fifth.numerator fifth.denominator)
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.output false false (quotient third fifth (by decide +kernel)).numerator
        (quotient third fifth (by decide +kernel)).denominator)
      (C*8^4) (C*8^2) ∧ (quotient third fifth (by decide +kernel)).toRat = 5/3 := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCore.exists_rational_quotient_machine_with_size_bounds
  exact ⟨q,M,C,hC,(hM third fifth (by decide +kernel)).1,by decide +kernel⟩

/-- The same machine handles the successful input and the zero divisor alike, with no input-specific control table. -/
example : ∃ (q : ℕ) (M : TM0.Machine (Option Bool) (Fin (q+1))) (C : ℕ), 0<C ∧
    Runs M (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input false false [true] [false,true] [true,true] [true,false,true])
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.output false false (quotient half threeFifths (by decide +kernel)).numerator
        (quotient half threeFifths (by decide +kernel)).denominator) (C*9^4) (C*9^2) ∧
    Runs M (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input false false [] [] [] []) [false] C C := by
  obtain ⟨q,M,C,hC,hM⟩ := uniform_checked_division_machine
  refine ⟨q,M,C,hC,?_,?_⟩
  · exact hM false false [true] [false,true] [true,true] [true,false,true]
  · simpa only [size,List.length_nil,Nat.add_zero,one_pow,Nat.mul_one,
      parsed_valid,List.any_nil,Bool.false_and,Bool.false_eq_true,ite_false] using
      hM false false [] [] [] []

/-- The exact quotient is compatible with the transport along the existing interval certificate; this example does not claim that the machine has run dyadic rounding. -/
example : ∃ c, Qatlib.Concepts.QueryComplexity.DegreeMethod.nativeDiv half.toEnc
    threeFifths.toEnc (1/4) 5 = some c ∧
    Qatlib.Foundations.IntervalArith.IntervalOps.Contains c (5/6 : ℝ) := by
  obtain ⟨c,hc,_,hv,_⟩ := quotient_interval half threeFifths (by decide +kernel)
    (1/4) 5 (by norm_num) (by decide +kernel)
  refine ⟨c,hc,?_⟩
  convert hv using 1
  norm_num [show (quotient half threeFifths (by decide +kernel)).toRat = 5/6
    from by decide +kernel]

/-- The actual representation length grows with `k`; the uniform budget also pays for reading and computing on the redundant zero positions. -/
example : ∃ (q : ℕ) (M : TM0.Machine (Option Bool) (Fin (q+1))) (C : ℕ), 0<C ∧
    ∀ k, Runs M (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.input false false (growingHalf k).numerator (growingHalf k).denominator
        threeFifths.numerator threeFifths.denominator)
      (Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionDivisionDefs.output false false (quotient (growingHalf k) threeFifths (by decide +kernel)).numerator
        (quotient (growingHalf k) threeFifths (by decide +kernel)).denominator)
      ((C*9^4)*(1+k)^4) ((C*9^2)*(1+k)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := exists_uniform_quotient_machine_with_family_size_bounds
  refine ⟨q,M,C,hC,?_⟩
  intro k
  exact (hM growingHalf (fun _ => threeFifths) 9 (by
    intro j
    simp only [size,growingHalf,threeFifths,List.length_cons,List.length_replicate,List.length_nil]
    omega) k (by decide +kernel)).1

end Qatlib.Stage.FinitePrecision.Division.Regression

end QatlibTests.FinitePrecisionCoreRegression
