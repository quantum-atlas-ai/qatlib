/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Parity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fundamental pair and quantitative growth on a positive ray
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}


/-- Smoothness of the primary solution. -/
theorem primary_smooth (d : ℕ) : ContDiff ℝ ∞ (primary d) :=
  smooth_solution d zero_le_one le_rfl

/-- Smoothness of the secondary solution. -/
theorem secondary_smooth (d : ℕ) : ContDiff ℝ ∞ (secondary d) :=
  smooth_solution d le_rfl zero_le_one

/-- The second derivative of the primary solution. -/
theorem primary_equation (d : ℕ) (x : ℝ) :
    HasDerivAt (deriv (primary d)) (potential d x * primary d x) x := by
  have h := (contDiff_infty_iff_deriv.mp (primary_smooth d)).2.differentiable (by simp) x
  rw [primary,← equation d zero_le_one le_rfl]
  exact h.hasDerivAt

/-- The second derivative of the secondary solution. -/
theorem secondary_equation (d : ℕ) (x : ℝ) :
    HasDerivAt (deriv (secondary d)) (potential d x * secondary d x) x := by
  have h := (contDiff_infty_iff_deriv.mp (secondary_smooth d)).2.differentiable (by simp) x
  rw [secondary,← equation d le_rfl zero_le_one]
  exact h.hasDerivAt

/-- The Wronskian of the normalized fundamental system is
identically one on the real line. -/
theorem wronskian (d : ℕ) (x : ℝ) :
    primary d x * deriv (secondary d) x - secondary d x * deriv (primary d) x = 1 := by
  let f := fun t => primary d t * deriv (secondary d) t - secondary d t * deriv (primary d) t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h₁ := ((primary_smooth d).differentiable (by simp) t).hasDerivAt
    have h₂ := ((secondary_smooth d).differentiable (by simp) t).hasDerivAt
    have he := (h₁.mul (secondary_equation d t)).sub (h₂.mul (primary_equation d t))
    convert he using 1
    ring
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0
  have hz := initial d zero_le_one (le_refl (0:ℝ))
  have ho := initial d (le_refl (0:ℝ)) zero_le_one
  change f x = 1
  rw [hh]
  simp [f,primary,secondary,hz.1,hz.2,ho.1,ho.2]

/-- The nth coefficient alone bounds the entire solution from
below on the nonnegative half-line. -/
theorem solution_lower {a b : ℝ} (d : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    (hx : 0 ≤ x) : terms d a b n*x^n ≤ solution d a b x :=
  ((entire d ha hb).converges x).le_tsum n (fun _ _ =>
    mul_nonneg (terms_nonnegative _ ha hb _) (pow_nonneg hx _))

/-- Each solution dominates every fixed polynomial power
on the positive ray, with a degree-dependent constant. -/
theorem grows (d n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x →
      c*x^n ≤ primary d x ∧ c*x^n ≤ secondary d x := by
  have h (j : ℕ) : 0 < terms d 1 0 (2*j) ∧ 0 < terms d 0 1 (2*j+1) := by
    induction j with
    | zero => simp [terms]
    | succ j ih =>
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega,Nat.mul_succ]
      exact ⟨terms_positive zero_le_one le_rfl ih.1,terms_positive le_rfl zero_le_one ih.2⟩
  refine ⟨_,lt_min (h n).1 (h n).2,fun x hx => ?_⟩
  have hx₀ := zero_le_one.trans hx
  constructor
  · exact (mul_le_mul (min_le_left _ _) (pow_le_pow_right₀ hx (by omega : n ≤ 2*n))
      (by positivity) (h n).1.le).trans (solution_lower d zero_le_one le_rfl _ hx₀)
  exact (mul_le_mul (min_le_right _ _) (pow_le_pow_right₀ hx (by omega : n ≤ 2*n+1))
    (by positivity) (h n).2.le).trans (solution_lower d le_rfl zero_le_one _ hx₀)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
