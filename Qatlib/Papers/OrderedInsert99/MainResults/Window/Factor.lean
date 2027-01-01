/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Window.Embedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral factors for the full complex Laurent window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}



theorem coefficients (q : ℤ → ℂ)
    (hs : ∀ r : ℤ, r < -(n:ℤ)+1 ∨ (n:ℤ)-1 < r → q r = 0)
    (hh : ∀ r : ℤ, q (-r) = star (q r)) (r : ℤ) :
    complexLaurentCoefficient (fun i : Fin n => q i.val) r = q r := by
  unfold complexLaurentCoefficient
  split
  next h =>
    split
    next hr =>
      rw [← hh, show -((r.natAbs:ℕ):ℤ) = r by omega]
    next hr =>
      change q ((r.natAbs:ℕ):ℤ) = q r
      rw [show ((r.natAbs:ℕ):ℤ) = r by omega]
  next h => exact (hs r (by omega)).symm

theorem window_factor (q : ℤ → ℂ)
    (hs : ∀ r : ℤ, r < -(n:ℤ)+1 ∨ (n:ℤ)-1 < r → q r = 0)
    (hh : ∀ r : ℤ, q (-r) = star (q r))
    (hp : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (laurentEvalWindow n q z).re) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n-1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → laurentEvalWindow n q z = ((‖P.eval z‖^2:ℝ):ℂ) := by
  let a := fun i : Fin n => q i.val
  have he : complexLaurentEval a = laurentEvalWindow n q := by
    ext z : 1
    simp only [complexLaurentEval, laurentEvalWindow, a, coefficients q hs hh]
  have hzero : (q 0).im = 0 := by
    have h := congrArg Complex.im (hh 0)
    simp only [neg_zero, Complex.star_def, Complex.conj_im] at h
    linarith
  have ha : complexLaurentNonnegative a := by
    refine ⟨?_, ?_⟩
    · simpa only [a, coefficients q hs hh] using hzero
    · rwa [he]
  obtain ⟨P, hd, hv, _⟩ := complex_laurent_circle_factor_polynomial a ha
  rw [he] at hv
  exact ⟨P, hd, hv⟩

theorem first_eval (n : ℕ) [NeZero n] (z : ℂ) (hz : ‖z‖ = 1) :
    laurentEvalWindow n (Q0Coeff n) z = ((‖(P0poly n).eval z‖^2:ℝ):ℂ) := by
  rw [← initial, evaluate, fejer_eq_abs_dirichlet_sq hz]
  rw [P0poly, eval_mul, eval_C, eval_finsetSum]
  simp only [eval_pow, eval_X, Fin.sum_univ_eq_sum_range (fun i => z ^ i),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Window
