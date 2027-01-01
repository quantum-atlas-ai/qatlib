/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Alphabet

@[expose] public section

/-!
# Correct order and phases of the factored selection
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

theorem phased_mul {p : Bool} {x y : ℂ} (A B : Operator D)
    (h : p = true → x*y ≠ 0) :
    phasedGate p x A * phasedGate p y B = phasedGate p (x*y) (A*B) := by
  cases p
  · rfl
  · have hx := left_ne_zero_of_mul (h rfl)
    have hy := right_ne_zero_of_mul (h rfl)
    simp only [phasedGate,ite_true,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Addressed.phase_mul hx hy,mul_comm (coefficientPhase y)]

theorem pair_word (U : Token m q → Operator D) (a b : Token m q) :
    word U ![a,b] = U b * U a := by
  change (1 * U b)*U a = _
  rw [Matrix.one_mul]

variable (L : Lists D m q) (t : ℝ)

/-- Single-entry identity for the phase convention of the compressed
selection. Padding and disabled zero entries remain part of the domain. -/
theorem access_eq (x : Record m q) :
    access (L.rows t) x = phasedGate x.1 (L.coeff t x.2.1 x.2.2) (L.gate x.2.1 x.2.2) := by
  rw [access,phasedGate]
  split <;> rfl

/-- On every valid record the two physical selections reproduce the
original operation, including its phase, in noncommuting order. -/
theorem product (x : Record m q) (hx : x.1 = true → L.coeff t x.2.1 x.2.2 ≠ 0) :
    word (run L t) (split x) = access (L.rows t) x := by
  rw [access_eq]
  rcases x with ⟨p,_|j,(_|k|⟨i,a,b⟩)⟩
  · simp [split,pair_word,run,Lists.coeff,Lists.gate,phasedGate,coefficientPhase]
  · simp only [split,pair_word,run,Matrix.one_mul]
  · change p = true → (-(t:ℂ)/2) *
      (star ((L.jumps i).coeff a) * (L.jumps i).coeff b) ≠ 0 at hx
    rw [←mul_assoc] at hx
    simp only [split,pair_word,run,Lists.coeff,Lists.gate]
    rw [phased_mul _ _ hx,mul_assoc]
  · simp [split,pair_word,run,Lists.coeff,Lists.gate,phasedGate,coefficientPhase_zero]
  · simp only [split,pair_word,run,Matrix.one_mul]
  · simp [split,pair_word,run,Lists.coeff,Lists.gate,phasedGate,coefficientPhase_zero]

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
