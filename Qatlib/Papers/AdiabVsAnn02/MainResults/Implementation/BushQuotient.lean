/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite divided differences normalized on the common eigenline

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- A centered quadratic observable is symmetric in position coordinates. -/
theorem change_swap (n : ℕ) (f g : ℕ → ℝ) :
    dot n (change n f) g = dot n (change n g) f := by
  unfold dot change
  exact sum_congr rfl fun _ _ => by ring

/-- Linearity of the centered change on two columns. -/
theorem change_combo (n : ℕ) (x y : ℝ) (f g : ℕ → ℝ) :
    change n (x • f+y • g) = x • change n f+y • change n g := by
  funext i
  simp only [change,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (P : Doublet n a) (Q : Doublet n b)

/-- First difference of the eigenstate after rescaling the second column to
have overlap one with the first. -/
def response (q : Bool) :=
  ((b-a)*dot n (P.vec q) (Q.vec q))⁻¹ • away n (P.vec q) (Q.vec q)

/-- First difference of the eigenvalue after removing the common shift. -/
def secant (q : Bool) := (Q.val q-0.25*(b-a)-P.val q)/(b-a)

/-- The centered first-order expectation at a single parameter. -/
def tangent (q : Bool) := dot n (change n (P.vec q)) (P.vec q)

/-- A second divided difference testing the state response. -/
def curvature (q : Bool) := dot n (change n (P.vec q)) (response P Q q)

/-- The finite response is perpendicular to its base column. -/
theorem response_orth (q : Bool) : dot n (P.vec q) (response P Q q) = 0 := by
  rw [response,dot_scale,away_orth (P.unit _),mul_zero]

/-- Returning the shift to the energy secant requires no spectral regularity. -/
theorem secant_eq (q : Bool) (hne : b ≠ a) :
    Q.val q-0.25*(b-a) = P.val q+(b-a)*secant P Q q := by
  rw [secant,mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  ring

variable {P Q}

/-- The divided column exists at every pair of distinct parameters in range. -/
theorem Regular.divisor (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    (b-a)*dot n (P.vec q) (Q.vec q) ≠ 0 := by
  apply mul_ne_zero (sub_ne_zero.mpr hne)
  intro he
  have hh := h.overlap h' q
  rw [he] at hh
  norm_num at hh

/-- Reconstruction of the target column with its actual phase and normalization. -/
theorem Regular.recover (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    Q.vec q = dot n (P.vec q) (Q.vec q) • P.vec q +
      ((b-a)*dot n (P.vec q) (Q.vec q)) • response P Q q := by
  rw [response,smul_inv_smul₀ (h.divisor h' hne q),away,add_sub_cancel]

/-- The response is uniformly bounded independently of the mesh and detuning. -/
theorem Regular.response_bound (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    mass₁ n (response P Q q) ≤ 3.5^2 := by
  rw [response,mass_scale,inv_pow,inv_mul_le_iff₀ (sq_pos_of_ne_zero (h.divisor h' hne q)),mul_pow]
  have hu := h.loss h' q
  rw [mul_pow] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (h.overlap h' q) (sq_nonneg (b-a)),
    sq_nonneg (b-a)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
