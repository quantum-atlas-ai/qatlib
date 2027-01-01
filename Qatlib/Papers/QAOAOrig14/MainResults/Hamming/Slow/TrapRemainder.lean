/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapPenalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite-size corrections to the matched cubic
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Set
variable {n w : ℕ} {s p D : ℝ}

private def slopeError (n p : ℝ) :=
  n*(21/2*p^2-12*p+5/2) - 7*p^2+10*p-8/3

private theorem expansion (n w : ℕ) (p : ℝ) :
    let x := (w:ℝ)-n*p
    residual n p w =
      (((7:ℝ)*w+(14*p-15)*n)/6+3/2)*x^2 +
      slopeError n p*x - (7*p-5)/2*p*(1-p)*(n:ℝ)^2 +
      p*(1-p)*(7*p-8)/3*n := by
  dsimp only [residual,pairs,fall,cost13,gSym,slopeError]
  push_cast
  ring

private theorem slope_error (hn : 1 ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) :
    |slopeError n p| ≤ 50*(n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := pow_le_pow_left₀ hp.1.le hp.2.le 2
  have h : |21/2*p^2-12*p+5/2| ≤ 25 := by
    rw [abs_le]
    constructor <;> linarith [hp.1,hp.2,sq_nonneg p]
  rw [abs_le] at h
  rw [slopeError,abs_le]
  constructor <;> linarith only [hp.1,hp.2,sq_nonneg p,h₂,hn',
    mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) n)]

private theorem quadratic (hw : w ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) :
    -(loss p*n)*((w:ℝ)-n*p)^2 ≤
      (((7:ℝ)*w+(14*p-15)*n)/6+3/2)*((w:ℝ)-n*p)^2 + penalty n w := by
  have h₀ : 0 ≤ (n:ℝ) := by positivity
  have h₁ : (w:ℝ) ≤ n := by exact_mod_cast hw
  have h₂ := mul_le_mul_of_nonneg_left hp.2.le h₀
  have h₃ := mul_nonneg h₀ hp.1.le
  have h₄ := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (2-7*p/3)) h₀
  have h₅ : -(loss p*n) ≤ ((7:ℝ)*w+(14*p-15)*n)/6+3/2+n/2 := by
    unfold loss
    linarith [Nat.cast_nonneg (α := ℝ) w]
  rw [penalty]
  split
  · have hx : |(w:ℝ)-n*p| ≤ n := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) w]
    have hu := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hu
    linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg ((w:ℝ)-n*p)),
      mul_le_mul_of_nonneg_left hu h₀,pow_nonneg h₀ 3]
  · rename_i h
    have hc : (3:ℝ)*n ≤ 7*w := by exact_mod_cast (show 3*n ≤ 7*w by omega)
    rw [add_zero]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold loss
    linarith only [hc,h₄]

/-- Uniform pointwise lower bound for the exact finite cubic on the
auxiliary right-well path, with no unquantified asymptotic terms. -/
theorem remainder_lower (hn : 1 ≤ n) (hw : w ≤ n) (hp : p ∈ Ioo (0:ℝ) 1) :
    let x := (w:ℝ)-n*p;
    -(loss p*n)*x^2 - 50*n * |x| - excess p*(n:ℝ)^2 - 3*n ≤
      residual n p w + penalty n w := by
  let x := (w:ℝ)-n*p
  have hl := mul_le_mul_of_nonneg_right (slope_error hn hp) (abs_nonneg x)
  rw [← abs_mul] at hl
  have hm := (abs_le.mp hl).1
  have hx : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1/2)]
  have hpq := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
  have hc : -3 ≤ p*(1-p)*(7*p-8)/3 := by
    linarith only [mul_nonneg hpq hp.1.le,hx]
  have he : (7*p-5)/2*p*(1-p) ≤ excess p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.1.le)
      (sub_nonneg.mpr hp.2.le)
  rw [expansion]
  dsimp only
  unfold x at hm
  linarith only [quadratic hw hp,hm,mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
