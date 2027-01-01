/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Plane

@[expose] public section

/-!
# Signed dyadic components with an explicit leading digit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.DyadicValue

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults

variable {D d n b l m : ℕ} {M x : ℝ} {z : ℂ}

/-- Spacing in one component of a matrix element. -/
def step (M : ℝ) (b : ℕ) := M / 2^b

theorem positive (h : 0 < M) (b : ℕ) : 0 < step M b := by
  unfold step
  positivity

/-- Magnitude rounded toward zero, measured in units of the step. -/
def magnitude (M : ℝ) (b : ℕ) (x : ℝ) := ⌊|x| / step M b⌋₊

theorem fits (h : 0 < M) (b : ℕ) (hx : |x| ≤ M) : magnitude M b x < 2^(b+1) := by
  have hx' : |x| / step M b ≤ ((2^b : ℕ) : ℝ) := by
    rw [div_le_iff₀ (positive h b),step,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)]
    exact hx
  have hm : magnitude M b x ≤ 2^b :=
    Nat.cast_le.mp ((Nat.floor_le (div_nonneg (abs_nonneg x) (positive h b).le)).trans hx')
  rw [pow_succ]
  have hn : 0 < 2^b := Nat.two_pow_pos _
  omega

/-- A bit contributes its unsigned binary weight or zero. -/
def digit (k i : ℕ) : ℝ := if k.testBit i then 2^i else 0

theorem reconstruct {k : ℕ} (hk : k < 2^b) :
    (∑ i : Fin b, digit k i.val) = (k : ℝ) := by
  induction b generalizing k with
  | zero =>
    rw [pow_zero] at hk
    simp [show k=0 by omega]
  | succ b ih =>
    rw [pow_succ] at hk
    have hl : k/2 < 2^b := by omega
    have he (i : Fin b) : digit k i.succ.val = 2*digit (k/2) i.val := by
      rw [digit,Fin.val_succ,Nat.testBit_succ,pow_succ',digit,mul_ite,mul_zero]
    have ho : digit k 0 = ((k%2:ℕ):ℝ) := by
      by_cases h : k%2=1
      · simp [digit,h]
      · simp [digit,show k%2=0 by omega]
    rw [Fin.sum_univ_succ]
    simp only [he,Fin.val_zero,ho,←Finset.mul_sum,ih hl]
    exact_mod_cast Nat.mod_add_div k 2

theorem mass (b : ℕ) : (∑ i : Fin b, (2:ℝ)^i.val) + 1 = 2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    linarith

end Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
