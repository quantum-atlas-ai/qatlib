/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.HspRecovery.Reduction.ModularReversibleWord

@[expose] public section

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.ModularReversibleWordCoreRegression
open Qatlib.Concepts.MatrixAccess.RitzPipeline

/-! # Strict consumer of the actual modular-addition and modular-multiplication word circuits

Checks complete carries, products, the zero modulus, arbitrary XOR output initial
values, and genuine in-place addition/subtraction and modular multiplication by a
coprime constant.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace ModularReversibleWordRegression

abbrev bits (w n : ℕ) : Qatlib.Foundations.PureStateMath.Reg w := Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat w n


example : booleanWordLSBValue 4 (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modAddResult 1 (bits 1 1) (bits 1 1) (bits 2 3)) = 2 := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_value 1 (bits 1 1) (bits 1 1) (bits 2 3)
  norm_num only [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value] at h
  exact h

example : booleanWordLSBValue 6 (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modAddResult 2 (bits 2 3) (bits 2 3) (bits 3 5)) = 1 := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_value 2 (bits 2 3) (bits 2 3) (bits 3 5)
  norm_num only [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value] at h
  exact h

example : booleanWordLSBValue 12 (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modMulResult 3 (bits 3 5) (bits 3 6) (bits 6 7)) = 2 := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_mul_value 3 (bits 3 5) (bits 3 6) (bits 6 7)
  norm_num only [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value] at h
  exact h

example : booleanWordLSBValue 8 (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modMulResult 2 (bits 2 3) (bits 2 3) (bits 4 0)) = 9 := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_mul_value 2 (bits 2 3) (bits 2 3) (bits 4 0)
  norm_num only [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value] at h
  exact h

example : booleanWordLSBValue 2 (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modAddResult 0 (bits 0 0) (bits 0 0) (bits 1 1)) = 0 := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_value 0 (bits 0 0) (bits 0 0) (bits 1 1)
  norm_num only [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value] at h
  exact h

example (w : ℕ) (a b : Qatlib.Foundations.PureStateMath.Reg w) (m : Qatlib.Foundations.PureStateMath.Reg (w+1)) (y : Qatlib.Foundations.PureStateMath.Reg (2*(w+1))) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modAddWord w))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (2*w+(w+1)) (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.addNodes w) (2*(w+1)) (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.input w (w+1) a b m) y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (2*w+(w+1)) (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.addNodes w) (2*(w+1)) (Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.input w (w+1) a b m)
        (fun j => y j ^^ Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.modAddResult w a b m j)) := Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_basis w a b m y

/-- Verifies the `actual_add_result` regression under its original hypotheses. -/
theorem actual_add_result : Qatlib.Concepts.HspRecovery.ReductionCore.Native.addFunction 3 (bits 3 5) (bits 3 7) (bits 3 6) = bits 3 4 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 3
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_function_value 3 (bits 3 5) (bits 3 7) (bits 3 6)
  have hr : Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalAdd (booleanWordLSBValue 3 (bits 3 7))
      (booleanWordLSBValue 3 (bits 3 5)) (booleanWordLSBValue 3 (bits 3 6)) =
      booleanWordLSBValue 3 (bits 3 4) := by norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value,Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalAdd]
  exact h.trans hr

/-- Verifies the `actual_sub_result` regression under its original hypotheses. -/
theorem actual_sub_result : Qatlib.Concepts.HspRecovery.ReductionCore.Native.subFunction 3 (bits 3 5) (bits 3 7) (bits 3 6) = bits 3 1 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 3
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.Native.sub_function_value 3 (bits 3 5) (bits 3 7) (bits 3 6)
  have hr : Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalSub (booleanWordLSBValue 3 (bits 3 7))
      (booleanWordLSBValue 3 (bits 3 5)) (booleanWordLSBValue 3 (bits 3 6)) =
      booleanWordLSBValue 3 (bits 3 1) := by norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value,Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalSub]
  exact h.trans hr

/-- Verifies the `actual_mul_result` regression under its original hypotheses. -/
theorem actual_mul_result : Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulFunction 3 (bits 3 5) (bits 3 7) (bits 3 6) = bits 3 2 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 3
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.Native.mul_function_value 3 (bits 3 5) (bits 3 7) (bits 3 6)
  have hr : Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalMul (booleanWordLSBValue 3 (bits 3 7))
      (booleanWordLSBValue 3 (bits 3 5)) (booleanWordLSBValue 3 (bits 3 6)) =
      booleanWordLSBValue 3 (bits 3 2) := by norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value,Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalMul]
  exact h.trans hr

example : Qatlib.Concepts.HspRecovery.ReductionCore.Native.addFunction 3 (bits 3 5) (bits 3 7) (bits 3 7) = bits 3 7 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 3
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_function_value 3 (bits 3 5) (bits 3 7) (bits 3 7)
  have hr : Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalAdd (booleanWordLSBValue 3 (bits 3 7))
      (booleanWordLSBValue 3 (bits 3 5)) (booleanWordLSBValue 3 (bits 3 7)) =
      booleanWordLSBValue 3 (bits 3 7) := by norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value,Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalAdd]
  exact h.trans hr

example : Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulInvBits 3 (bits 3 5) (bits 3 7) = bits 3 3 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 3
  norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulInvBits, bits, Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value, Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.inverseCoefficient, Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.xgcd_zero_left]

example : Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWord 3 (bits 3 5) (bits 3 7)))
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWork 3) 3 (bits 3 6) (fun _ => false))) =
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWork 3) 3 (bits 3 4) (fun _ => false)) := by
  rw [Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_basis 3 (bits 3 5) (bits 3 7) (bits 3 6),actual_add_result]

example : Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.Native.subWord 3 (bits 3 5) (bits 3 7)))
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWork 3) 3 (bits 3 6) (fun _ => false))) =
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWork 3) 3 (bits 3 1) (fun _ => false)) := by
  rw [Qatlib.Concepts.HspRecovery.ReductionCore.Native.sub_basis 3 (bits 3 5) (bits 3 7) (bits 3 6),actual_sub_result]

example : Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulWord 3 (bits 3 5) (bits 3 7)))
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulWork 3) 3 (bits 3 6) (fun _ => false))) =
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulWork 3) 3 (bits 3 2) (fun _ => false)) := by
  have hc : (booleanWordLSBValue 3 (bits 3 5)).Coprime (booleanWordLSBValue 3 (bits 3 7)) := by
    norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value]
  rw [Qatlib.Concepts.HspRecovery.ReductionCore.Native.mul_basis 3 (bits 3 5) (bits 3 7) (bits 3 6) hc,actual_mul_result]

example : Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulWord 3 (bits 3 5) (bits 3 0)))
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulWork 3) 3 (bits 3 6) (fun _ => false))) =
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 3 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulWork 3) 3 (bits 3 6) (fun _ => false)) :=
  Qatlib.Concepts.HspRecovery.ReductionCore.Native.mul_basis_zero 3 _ _ _ (by norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value])

example : Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulFunction 1 (bits 1 1) (bits 1 1) (bits 1 0) = bits 1 0 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 1
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.Native.mul_function_value 1 (bits 1 1) (bits 1 1) (bits 1 0)
  have hr : Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalMul (booleanWordLSBValue 1 (bits 1 1))
      (booleanWordLSBValue 1 (bits 1 1)) (booleanWordLSBValue 1 (bits 1 0)) =
      booleanWordLSBValue 1 (bits 1 0) := by norm_num [bits,Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value,Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.totalMul]
  exact h.trans hr

example (a m x : Qatlib.Foundations.PureStateMath.Reg 0) : Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWord 0 a m))
    (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 0 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWork 0) 0 x (fun _ => false))) =
    Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput 0 (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWork 0) 0 x (fun _ => false)) := by
  have h := Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_basis 0 a m x
  have he : Qatlib.Concepts.HspRecovery.ReductionCore.Native.addFunction 0 a m x = x := Subsingleton.elim _ _
  simpa only [he] using h

example : Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulInvBits 1 (bits 1 1) (bits 1 1) = bits 1 0 := by
  apply Qatlib.Concepts.HspRecovery.ReductionCore.Bits.lsb_injective 1
  norm_num [Qatlib.Concepts.HspRecovery.ReductionCore.Native.mulInvBits, bits, Qatlib.Concepts.HspRecovery.ReductionCore.Bits.ofNat_value, Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.inverseCoefficient, Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec, Nat.xgcd_zero_left]

example (w : ℕ) (a m : Qatlib.Foundations.PureStateMath.Reg w) :
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionCompile (Qatlib.Concepts.HspRecovery.ReductionCore.Native.subWord w a m)) ≤ 1200*w^2+3845*w+1980 := by
  rw [Qatlib.Concepts.GateVocabulary.LocalReflectionGates.gateCount_reflectionCompile]
  change (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.reflectionAdjoint (Qatlib.Concepts.HspRecovery.ReductionCore.Native.addWord w a m)).length ≤ _
  rw [(Native.add_inverse w a m).2]
  exact (Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_resources w a m).2.1

example (w : ℕ) (a b : Qatlib.Foundations.PureStateMath.Reg w) :
    (!(booleanWordCondSubResult w a b (Fin.last w))) =
      decide (booleanWordLSBValue w a < booleanWordLSBValue w b) := Qatlib.Concepts.HspRecovery.ReductionCore.Bits.cond_sub_less_flag w a b

#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.clean_modular_arithmetic_word_correctness_and_resources
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_basis
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Native.sub_basis
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Native.mul_basis
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Native.add_resources
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Native.mul_resources
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Arithmetic.inverse_coefficient_spec
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.InPlace.basis
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.Guarded.result
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_value
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_mul_value
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_basis
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_mul_basis
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_add_resources
#print axioms Qatlib.Concepts.HspRecovery.ReductionCore.ModularReversibleWord.mod_mul_resources
end ModularReversibleWordRegression

end

end QatlibTests.ModularReversibleWordCoreRegression
