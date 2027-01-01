/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Classical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cotangent correction from the momentum query itself
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}



variable [NeZero n]

omit [NeZero n] in
theorem imaginary (p q : Idx n) (h : p.val%2 ≠ q.val%2) :
    (queryAmp n p q).im = Real.cos (momAngle n p q) / Real.sin (momAngle n p q) / n := by
  rw [queryAmp, ite_eq_left (by omega), ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.div_ofReal_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.I_re,
    Complex.I_im, Real.cos_neg, zero_mul, zero_add, one_mul]
  ring

/-- Cotangent correction, with sign following the q-p convention.
Its square is independent of the opposite p-q choice. -/
def correction (n t : ℕ) (p : Idx n) :=
  (sqrt n)⁻¹ * ∑ q ∈ modes n t,
    (Real.cos (momAngle n p q) / Real.sin (momAngle n p q)) * value n t q

theorem correction_eq (t : ℕ) (p : Idx n) (hp : p ∈ modes n (t+1)) :
    correction n t p = sqrt n * (queryStep n (wave n t) p).im := by
  have hf : (queryStep n (wave n t) p).im =
      ∑ q ∈ modes n t, (queryAmp n p q * wave n t q).im := by
    rw [queryStep, Complex.im_sum]
    symm
    apply sum_subset (subset_univ _)
    intro q _ hq
    rw [active n t q (mt (on_mode n t q).mpr hq), mul_zero, Complex.zero_im]
  rw [correction, hf, mul_sum, mul_sum]
  apply sum_congr rfl
  intro q hq
  have h₀ := (on_mode _ _ _).mp hp
  have h₁ := (on_mode _ _ _).mp hq
  rw [wave, Complex.mul_im, imaginary p q (by omega), Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add]
  have he : sqrt n * (n:ℝ)⁻¹ = (sqrt n)⁻¹ := by
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    field_simp
    exact Real.sq_sqrt hn.le
  rw [← he]
  ring

theorem corrected (t : ℕ) (p : Idx n) (hp : p ∈ modes n (t+1)) :
    sqrt (prob n t + correction n t p ^ 2) = sqrt n * value n (t+1) p := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [step, correction_eq t p hp, probability]
  suffices h : (sqrt n*‖queryStep n (wave n t) p‖)^2 =
      total n t ^ 2 / n + (sqrt n * (queryStep n (wave n t) p).im)^2 by
    rw [← h, Real.sqrt_sq (by positivity)]
  rw [mul_pow, Real.sq_sqrt hn.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    query_re t p hp, mul_pow, Real.sq_sqrt hn.le]
  field_simp

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
