/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paying the exact slope error from the comparison spacing
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Set
variable {n w : ℕ} {s p D : ℝ}

/-- Total quadratic loss after absorbing the finite-size linear term. -/
def quadraticLoss (s p D : ℝ) := s*loss p+D/100

/-- Constant cost of replacing the pointwise cubic by a quadratic
lower estimate at the matched bias. -/
def constantLoss (s p D : ℝ) := s*excess p+D/50

/-- All finite estimates apply as soon as n is large relative to
the inverse squared comparison spacing. -/
theorem Matched.large (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1)
    (hn : 100000000 ≤ (n:ℝ)*D^2) : 1000000 ≤ (n:ℝ)*D := by
  have hd := h.positive hs.2
  linarith only [hn,mul_le_mul_of_nonneg_left (h.upper hs)
    (show 0 ≤ (n:ℝ)*D by positivity)]

private theorem pay_linear (hD : 0 < D) (hn : 100000000 ≤ (n:ℝ)*D^2) (x : ℝ) :
    50*n * |x| ≤ D/100*n*x^2 + D/100*(n:ℝ)^2 := by
  apply le_of_mul_le_mul_left _ hD
  have h := sq_nonneg (D * |x|-2500)
  rw [show (D * |x|-2500)^2 = D^2*x^2-5000*D * |x|+2500^2 by
    rw [sub_sq,mul_pow,sq_abs];ring] at h
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h,Nat.cast_nonneg (α := ℝ) n]

/-- The exact right-well remainder dominates a quadratic with a
controlled constant at every physical layer. -/
theorem Matched.layer (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1)
    (hn : 100000000 ≤ (n:ℝ)*D^2) (hn' : 1 ≤ n) (hw : w ≤ n) :
    -(quadraticLoss s p D*n)*((w:ℝ)-n*p)^2 - constantLoss s p D*(n:ℝ)^2 ≤
      s*(residual n p w+penalty n w) := by
  let x := (w:ℝ)-n*p
  have h₁ := mul_le_mul_of_nonneg_left (remainder_lower hn' hw h.interior) hs.1
  have h₂ := mul_le_mul_of_nonneg_right hs.2.le (show 0 ≤ 50*n * |x| by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hs.2.le (show 0 ≤ (3:ℝ)*n by positivity)
  have h₄ := pay_linear (h.positive hs.2) hn x
  have h₅ := mul_le_mul_of_nonneg_right (h.large hs hn) (Nat.cast_nonneg (α := ℝ) n)
  unfold x at h₂ h₄
  unfold quadraticLoss constantLoss
  linarith only [h₁,h₂,h₃,h₄,h₅,Nat.cast_nonneg (α := ℝ) n]

/-- The total charge on a vector perpendicular to the trial mode
leaves at least one tenth of the level spacing. -/
theorem Matched.budget (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1) :
    3/2*quadraticLoss s p D + constantLoss s p D ≤ 9/10*D := by
  unfold quadraticLoss constantLoss
  linarith only [h.allowance hs,h.positive hs.2]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
