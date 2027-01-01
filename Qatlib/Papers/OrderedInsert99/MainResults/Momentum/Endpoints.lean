/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoints and normalization of the exact invariant insertion path
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}



/-- The terminal polynomial is the constant one in the forward powers convention. -/
def unitVector (n : ℕ) (j : Fin n) : ℂ := if j.val = 0 then 1 else 0

theorem start_supported (n : ℕ) : Supported 0 (startState n) := by
  intro i h
  exact ite_eq_right (by omega)

variable [NeZero n]

theorem start_decode (n : ℕ) [NeZero n] : decode (startState n) = tiDirichletVec n := by
  ext i : 1
  rw [decode, sum_eq_single (0 : Idx n)]
  · simp [startState, tiMomentumRoot, tiDirichletVec]
  · intro q _ hq
    have h : q.val ≠ 0 := fun he => hq (Fin.ext he)
    simp [startState, h]
  · simp

theorem start_encode (n : ℕ) [NeZero n] : encode 0 (tiDirichletVec n) = startState n := by
  rw [← start_decode, encode_decode (start_supported n)]

theorem start_norm (n : ℕ) [NeZero n] : ∑ p, Complex.normSq (startState n p) = 1 := by
  rw [sum_eq_single (0 : Idx n)]
  · simp [startState]
  · intro q _ hq
    have h : q.val ≠ 0 := fun he => hq (Fin.ext he)
    simp [startState, h]
  · simp

theorem eval_one (n : ℕ) [NeZero n] (z : ℂ) : tiPolyEval (unitVector n) z = 1 := by
  rw [tiPolyEval, sum_eq_single (0 : Fin n)]
  · simp [unitVector]
  · intro q _ hq
    have h : q.val ≠ 0 := fun he => hq (Fin.ext he)
    simp [unitVector, h]
  · simp

theorem target_encode (n t : ℕ) [NeZero n] :
    encode t (unitVector n) = targetAmp n (t%2) := by
  ext i : 1
  simp [encode, eval_one, targetAmp]

theorem target_decode (n t : ℕ) [NeZero n] :
    decode (targetAmp n (t%2)) = unitVector n := by
  rw [← target_encode, decode_encode]

omit [NeZero n] in
theorem phase_norm (a : Idx n → ℝ) (x : Idx n → ℂ) (p : Idx n) :
    ‖phaseApply a x p‖ = ‖x p‖ := by
  simp [phaseApply]

omit [NeZero n] in
theorem phase_preserves (a : Idx n → ℝ) (x : Idx n → ℂ) :
    ∑ p, Complex.normSq (phaseApply a x p) = ∑ p, Complex.normSq (x p) := by
  simp only [Complex.normSq_eq_norm_sq, phase_norm]

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
