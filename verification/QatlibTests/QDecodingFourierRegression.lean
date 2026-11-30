/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QDecoding23.MainResults.FourierDecoding
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Fourier decoding on binary words

These consumers use the primitive character of the binary field, a complex amplitude
vector, a proper two-coordinate repetition code, and a strictly interior noise rate.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.QDecoding23.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QDecoding23.MainResults

namespace QatlibTests.QDecodingFourierRegression

/-- The kernel of the binary parity check is the length-two repetition code. -/
private def repetition : Submodule (ZMod 2) (FVec (ZMod 2) 2) :=
  (dotLM (fun _ : Fin 2 => (1 : ZMod 2))).ker

/-- The all-ones binary word is dual to the repetition code. -/
private theorem ones_mem_dual :
    (fun _ : Fin 2 => (1 : ZMod 2)) ∈ dualCode repetition := by
  intro c hc
  change dotLM (fun _ : Fin 2 => (1 : ZMod 2)) c = 0 at hc
  simpa [dotLM, dotBilin] using hc

/-- A single nonzero coordinate has a nonzero pairing with the repeated word. -/
private theorem single_not_mem_dual :
    (![1, 0] : FVec (ZMod 2) 2) ∉ dualCode repetition := by
  intro h
  have hc : (fun _ : Fin 2 => (1 : ZMod 2)) ∈ repetition := by
    change dotLM (fun _ : Fin 2 => (1 : ZMod 2)) (fun _ => 1) = 0
    simp [dotLM, Fin.sum_univ_two]
    decide
  have hz := h (fun _ => 1) hc
  simp [dotBilin, Fin.sum_univ_two] at hz

example :
    letI := Fintype.ofFinite repetition
    (∑ c : repetition, charFun ZMod.stdAddChar (c : FVec (ZMod 2) 2) ![1, 0]) = 0 := by
  classical
  let := Fintype.ofFinite repetition
  simpa [single_not_mem_dual] using
    sum_code_char (ZMod.isPrimitive_stdAddChar 2) repetition ![1, 0]

example :
    letI := Fintype.ofFinite repetition
    let f := basisVec (0 : FVec (ZMod 2) 2)
    let y : FVec (ZMod 2) 2 := fun _ => 1
    qft ZMod.stdAddChar (fun x => (1 / 2 : ℂ) *
      ∑ c : repetition, shiftOp (c : FVec (ZMod 2) 2) f x) y =
        (1 / 2 : ℂ) * Fintype.card repetition * qft ZMod.stdAddChar f y := by
  classical
  let := Fintype.ofFinite repetition
  simpa [ones_mem_dual] using
    qft_code_superposition (ZMod.isPrimitive_stdAddChar 2) repetition
      (basisVec (0 : FVec (ZMod 2) 2)) (1 / 2) (fun _ => 1)

/-- A binary amplitude vector with two nonzero entries and a relative phase. -/
private noncomputable def phased : QState (FVec (ZMod 2) 1) :=
  fun x => if x 0 = 0 then 1 else Complex.I

example :
    Inner (qft ZMod.stdAddChar phased)
      (qft ZMod.stdAddChar (basisVec (fun _ => 1))) =
      Inner phased (basisVec (fun _ => 1)) :=
  qft_preserves_inner (ZMod.isPrimitive_stdAddChar 2) phased _

example :
    ‖(WithLp.toLp 2 (qft ZMod.stdAddChar phased) : EuclideanSpace ℂ (FVec (ZMod 2) 1))‖ =
      ‖(WithLp.toLp 2 phased : EuclideanSpace ℂ (FVec (ZMod 2) 1))‖ :=
  qft_preserves_euclidean_norm (ZMod.isPrimitive_stdAddChar 2) phased

example :
    qft ZMod.stdAddChar (fun x : FVec (ZMod 2) 1 => qaryUsdState (1 / 8) 0 (x 0)) 0 =
      qaryUsdState (perpProb 2 (1 / 8)) (0 : ZMod 2) 0 := by
  simpa using qft_single_symbol_noise (ZMod.isPrimitive_stdAddChar 2)
    (1 / 8) (by norm_num) (by norm_num) 0

example :
    qft ZMod.stdAddChar (fun x : FVec (ZMod 2) 1 => qaryUsdState (1 / 8) 1 (x 0))
      (fun _ => 1) =
        ZMod.stdAddChar (1 : ZMod 2) * qaryUsdState (perpProb 2 (1 / 8)) (0 : ZMod 2) 1 := by
  simpa [charFun] using qft_shifted_single_symbol_noise (ZMod.isPrimitive_stdAddChar 2)
    (1 / 8) (by norm_num) (by norm_num) (fun _ => 1) (fun _ => 1)

end QatlibTests.QDecodingFourierRegression
