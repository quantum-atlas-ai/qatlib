/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import Qatlib.Concepts.FourierRecovery.ModularFourier.DecodedFourierReadout

/-!
# Concrete modular Fourier consumers

The power circuit computes a nontrivial residue modulo five. Clock readout uses a genuine
rotation cutoff, and the decoder is exercised on both accepted and rejected records.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FourierRecovery.ModularFourier
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Matrix

namespace QatlibTests.ModularFourierReadout

/-- The two-bit clock value three is the all-true word in the Fourier convention. -/
private theorem clock_three : regValue 2 (fun _ => true) = 3 := by
  norm_num [regValue, Fin.sum_univ_two]

example : booleanWordLSBValue 3 (powerBits 2 3 2 5 (fun _ => true)) = 3 := by
  rw [power_bits_value _ _ _ _ (by decide) (by decide), clock_three]
  decide

example :
    let k := (powerGraph 2 3 2 5).nodes
    Run 1 (reflectionCompile (powerWord 2 3 2 5))
      (Ket (booleanDAGInput 2 k 3 (fun _ => true) (fun _ => false))) =
      Ket (booleanDAGInput 2 k 3 (fun _ => true) (Bits.ofNat 3 3)) := by
  simpa only [Bool.false_xor, powerBits, clock_three, show (2 : ℕ) ^ 3 % 5 = 3 by decide] using
    power_word_basis 2 3 2 5 (fun _ => true) (fun _ => false)

example :
    reflectionProgramMatrix (reflectionAdjoint (powerWord 2 3 2 5)) *
      reflectionProgramMatrix (powerWord 2 3 2 5) = 1 :=
  (power_word_legal_inverse 2 3 2 5).2

example : booleanWordLSBValue 3
    (Native.subFunction 3 (Bits.ofNat 3 4) (Bits.ofNat 3 5) (Bits.ofNat 3 2)) = 3 := by
  norm_num [Native.sub_function_value, Bits.ofNat_value, Arithmetic.totalSub]

/-- A record is accepted only on tag true at the requested Fourier label. -/
private def decodeAt {n : ℕ} (j : Fin (2 ^ n)) (p : Reg n × Bool) : Option (Fin (2 ^ n)) :=
  if p.2 && decide (bitVecEquiv n p.1 = j) then some j else none

example : decodeAt (n := 3) 3 ((bitVecEquiv 3).symm 3, true) = some 3 := by simp [decodeAt]

example : decodeAt (n := 3) 3 ((bitVecEquiv 3).symm 3, false) = none := rfl

example : firstDecoded (decodeAt (n := 3) 3) [] = none :=
  (first_decoded_eq_none _ _).2 (by simp)

example : firstDecoded (decodeAt (n := 3) 3) [((bitVecEquiv 3).symm 3, false),
    ((bitVecEquiv 3).symm 3, true)] = some 3 := by
  simp [firstDecoded, decodeAt]

example : (approxLocalQFT 8 5).length < (localQFT 8).length ∧
    Real.pi * 8 / (2 ^ 5 : ℝ) < 1 := by
  refine ⟨by decide, ?_⟩
  have hp := Real.pi_lt_four
  norm_num
  linarith

example (c : QState (Reg 1)) (y : Reg 1) :
    BornProb (Run 1 (taggedReadoutCircuit 1 0 Bool) (taggedState (fun _ => true) c))
      (y,false) = 0 := by
  rw [taggedReadoutCircuit, tagged_fourier_born]
  simp

example (y : Reg 1) :
    BornProb (Run 1 (taggedFourierCircuit Bool [.h 0])
      (taggedState (fun _ => true) (Ket (fun _ : Fin 1 => false)))) (y,true) = 1 / 2 := by
  rw [tagged_fourier_born]
  have hentry : localGateMatrix (LocalQFTGate.h (0 : Fin 1)) y (fun _ => false) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [localGateMatrix, hadamard_apply_false]
  simp only [Finset.filter_const, ite_true, localProgramMatrix_cons, localProgramMatrix_nil,
    Matrix.one_mul, Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  rw [hentry, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]

example :
    let ψ := taggedState (fun x : Reg 8 => x 0) (Ket ((bitVecEquiv 8).symm 3))
    let event := decodedEvent (decodeAt (n := 8) 3) {some 3}
    |MeasureProb (Run 1 (taggedReadoutCircuit 8 5 Bool) ψ) event -
      MeasureProb (ApplyGate (TensorGate
        (relabelGate (bitVecEquiv 8).symm (QFTMatrix (2 ^ 8)))ᴴ (1 : Matrix Bool Bool ℂ)) ψ)
        event| ≤ Real.pi * 8 / (2 ^ 5 : ℝ) :=
  tagged_decoded_truncation 8 5 (decodeAt 3) _
    (tagged_state_normalized (fun x : Reg 8 => x 0) _
      (normalized_ket ((bitVecEquiv 8).symm 3))) {some 3}

#print axioms power_word_prepares_tagged_state
#print axioms power_word_legal_inverse
#print axioms tagged_fourier_born
#print axioms exact_tagged_readout_born
#print axioms tagged_decoded_truncation
#print axioms first_decoded_eq_none

end QatlibTests.ModularFourierReadout
