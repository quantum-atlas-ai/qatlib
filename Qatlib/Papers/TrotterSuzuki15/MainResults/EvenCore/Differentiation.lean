/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Convergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smoothness and termwise differentiation of the real series
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


variable {a : ℕ → ℝ}

/-- Splitting off the constant term of the convergent series. -/
theorem Coefficients.split (h : Coefficients a) (x : ℝ) :
    value a x = a 0 + ∑' n : ℕ, a (n+1)*x^(n+1) := by
  simpa only [value,pow_zero,mul_one] using (h.converges x).tsum_eq_zero_add

/-- The value of the series at the origin. -/
theorem Coefficients.origin (h : Coefficients a) : value a 0 = a 0 := by
  rw [h.split]
  simp

/-- Termwise differentiation of the real series on each
bounded interval, using the radius estimate one degree up. -/
theorem Coefficients.velocity (h : Coefficients a) (x : ℝ) :
    HasDerivAt (value a) (value (differentiated a) x) x := by
  let R := |x|+1
  let F := fun (n : ℕ) (t : ℝ) => a (n+1)*t^(n+1)
  let G := fun (n : ℕ) (t : ℝ) => differentiated a n*t^n
  have hs : Summable fun n => differentiated a n*R^n := h.derivative.converges R
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have hd (n : ℕ) (t : ℝ) (_ : t ∈ Ioo (-R) R) : HasDerivAt (F n) (G n t) t := by
    have hh := (hasDerivAt_pow (n+1) t).const_mul (a (n+1))
    rw [show G n t = a (n+1) * (((n+1:ℕ):ℝ) * t^(n+1-1)) by
      unfold G differentiated
      rw [Nat.add_sub_cancel,Nat.cast_succ]
      ring]
    exact hh
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (-R) R) :
      ‖G n t‖ ≤ differentiated a n * R^n := by
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.derivative.1 n),abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ht).le n) (h.derivative.1 n)
  have hc : Summable (fun n => F n x) := (summable_nat_add_iff 1).mpr (h.converges x)
  have he := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo hd hb hx hc hx
  have eq : value a = fun t => a 0 + ∑' n, F n t := funext (h.split)
  rw [eq]
  exact he.const_add _

/-- Ordinary derivatives are represented by the shifted
coefficient sequence everywhere on the real axis. -/
theorem Coefficients.deriv_eq (h : Coefficients a) :
    deriv (value a) = value (differentiated a) :=
  funext fun x => (h.velocity x).deriv

/-- All higher derivatives exist and are continuous. -/
theorem Coefficients.smooth (h : Coefficients a) : ContDiff ℝ ∞ (value a) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing a with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (h.velocity x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,h.deriv_eq]
    exact ⟨fun x => (h.velocity x).differentiableAt,by simp,ih h.derivative⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
