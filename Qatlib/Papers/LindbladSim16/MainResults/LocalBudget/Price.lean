/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBudget.Logarithm
public import Qatlib.Papers.LindbladSim16.MainResults.LocalLists.Normalization

@[expose] public section

/-!
# A fixed support-dependent polynomial multiplying the local time budget
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBudget

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (scale accuracy length time_ge time_pos precision_pos length_gt denominator)

variable {x y a b c t ε : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli (width)
open Qatlib.Papers.LindbladSim16.MainResults.LocalLists (Data Form overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary (Achieves)
open Polynomial

variable {D n k p m q : ℕ} {v : Fin D ≃ Reg n}

/-- Polynomial length of the common address alphabet. -/
def alphabet (k : ℕ) : Polynomial ℕ := (X*4+1)^k

theorem alphabet_eval (k n : ℕ) : (alphabet k).eval n = width n k := by
  simp only [alphabet,eval_pow,eval_add,eval_mul,eval_X,eval_ofNat,eval_one,LocalPauli.width_eq]

/-- Multiplier from the coefficient Gram factorization. -/
def inflation (k : ℕ) : Polynomial ℕ :=
  C (4^k) + alphabet k * C ((4^k)^2)

theorem inflation_eval (k n : ℕ) : (inflation k).eval n = overhead n k := by
  simp only [inflation,eval_add,eval_mul,eval_C,alphabet_eval,overhead]

/-- The polynomial absorbs the normalization, the ordinary
gate compilation and the constant in the logarithmic comparison. -/
def price (k : ℕ) : Polynomial ℕ :=
  5*(inflation k+1)^3*Ordinary.family (alphabet k) (alphabet k)

theorem price_eval (k n : ℕ) :
    (((price k).eval n:ℕ):ℝ) =
      80*((Ordinary.price n (width n k) (width n k):ℕ):ℝ)*((overhead n k:ℝ)+1)^3 := by
  simp only [price,eval_mul,eval_pow,eval_add,eval_one,eval_ofNat,
    inflation_eval,Ordinary.family_eval,alphabet_eval]
  push_cast
  ring

theorem time (L : Data v k p m) {R : Lists D q q} (ht : 0 ≤ t)
    (h : R.scale ≤ overhead n k*L.size) :
    t*R.scale ≤ overhead n k*(t*L.size) := by
  rw [mul_left_comm (overhead n k:ℝ)]
  exact mul_le_mul_of_nonneg_left h ht

/-- The same logarithmic factor applies to the original norm
even when the actual Pauli scale drops by cancellation. -/
theorem account (L : Data v k p m) {R : Lists D (width n k) (width n k)}
    (ht : 0 ≤ t) (he : 0 < ε) (h : R.scale ≤ overhead n k*L.size) :
    (Ordinary.price n (width n k) (width n k):ℝ) *
      factor (scale (t*R.scale)) (accuracy ε) ≤
      (((price k).eval n:ℕ):ℝ)/16 * factor (scale (t*L.size)) (accuracy ε) := by
  have hb := compare (mul_nonneg ht L.size_nonneg) (Nat.cast_nonneg _) (time L ht h) he
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
  rw [price_eval]
  ring

end Qatlib.Papers.LindbladSim16.MainResults.LocalBudget
