/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCore

@[expose] public section

open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionCore

namespace QatlibTests.FinitePrecisionBridgeRegression
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionExecution
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionMachine
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionExtDefs
open Qatlib.Concepts.QueryComplexity.DegreeMethod.NativeName

/-! # Consumers for the actual reading, multiplication, cleanup, the uniform machine, and the true cost -/

namespace Qatlib.Stage.FinitePrecision.Regression

open Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec (Bits Runs binaryValue)
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
def three : Bits := [true,true]
def two : Bits := [false,true]

example : sourceSteps three two = 33 := by rfl
example : mulInput three two = [true,false,false,true,true,true,true] := by rfl

/-- A non-palindromic multiplier, checking the input reversal, the Horner order, the output reversal, and the master cleanup one by one. -/
example : stackRun Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionExtDefs.program 33 (TM2.init (5 : Fin 6) (mulInput three two).reverse) =
    some ⟨none,MulVar.init,Function.update (fun _ => []) (2 : Fin 6)
      [false,true,true,false].reverse⟩ := raw_execution three two

example : binaryValue [false,true,true,false] = 6 := by decide +kernel
example : sourceSteps [] [] = 6 := by rfl

/-- With empty input the machine still genuinely performs the reads and halts; it does not masquerade as a zero-step program. -/
example : stackRun Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionExtDefs.program 6 (TM2.init (5 : Fin 6) (mulInput [] []).reverse) =
    some ⟨none,MulVar.init,Function.update (fun _ => []) (2 : Fin 6) []⟩ := raw_execution [] []

/-- The same fixed TM0 machine implements both the nonzero multiplication and the zero boundary, with clean tapes and per-timestep access bounds. -/
example : ∃ (q : ℕ) (M : TM0.Machine (Option Bool) (Fin (q+1))) (C : ℕ), 0<C ∧
    Runs M (mulInput three two) [false,true,true,false] (C*5^4) (C*5^2) ∧
    Runs M (mulInput [] []) [] C C := by
  obtain ⟨q,M,C,hC,hM⟩ := uniform_mul_machine
  refine ⟨q,M,C,hC,?_,?_⟩
  · exact hM three two
  · simpa only [inputSize,List.length_nil,Nat.add_zero,one_pow,Nat.mul_one,Qatlib.Concepts.QueryComplexity.DegreeMethod.mulAcc] using hM [] []

end Qatlib.Stage.FinitePrecision.Regression

end QatlibTests.FinitePrecisionBridgeRegression
