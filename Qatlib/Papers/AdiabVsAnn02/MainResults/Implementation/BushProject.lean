/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTrialPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact root projection and the quadratic cost of rotating a unit direction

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

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- Projection onto the moving local ground vector, without a cutoff. -/
def lower (n : ℕ) (s : ℝ) (u : ℕ → ℝ × ℝ) (i : ℕ) := pair₂ (ray n s i) (u i)

/-- Component of a vector orthogonal to a real unit column. -/
def perpendicular (v w : ℝ × ℝ) := w-pair₂ v w • v

/-- Exact mass of the omitted component. -/
theorem perpendicular_mass (h : mass₂ v = 1) (w : ℝ × ℝ) :
    mass₂ (perpendicular v w) = mass₂ w-pair₂ v w^2 := by
  simp only [mass₂,perpendicular,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,pair₂] at *
  linear_combination (v.1*w.1+v.2*w.2)^2*h

/-- The parallel component of a unit-vector chord is second order in
the chord length. This is essential at the subleading scale. -/
theorem chord_projection {v' : ℝ × ℝ} (h : mass₂ v = 1) (h' : mass₂ v' = 1) (w : ℝ × ℝ) :
    pair₂ (v'-v) w = pair₂ (v'-v) (perpendicular v w)-mass₂ (v'-v)/2*pair₂ v w := by
  simp only [mass₂,perpendicular,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,pair₂] at *
  linear_combination (v.1*w.1+v.2*w.2)/2*h' - (v.1*w.1+v.2*w.2)/2*h

/-- A rotating projection error depends on the omitted norm to first order
in the rotation, and on the full norm only to second order. -/
theorem chord_square {v' : ℝ × ℝ} (h : mass₂ v = 1) (h' : mass₂ v' = 1)
    (hd : mass₂ (v'-v) ≤ d) (w : ℝ × ℝ) :
    pair₂ (v'-v) w^2 ≤ 2*d*(mass₂ w-pair₂ v w^2)+d^2/2*mass₂ w := by
  have ht := (pair_bound₂ _ _).trans
    (mul_le_mul_of_nonneg_right hd (mass₂_nonneg (perpendicular v w)))
  rw [perpendicular_mass h] at ht
  have hu := pair_bound₂ v w
  rw [h,one_mul] at hu
  have hx := mul_le_mul (pow_le_pow_left₀ (mass₂_nonneg _) hd 2) hu (sq_nonneg _) (sq_nonneg _)
  rw [chord_projection h h' w]
  linarith only [ht,hx,sq_nonneg (pair₂ (v'-v) (perpendicular v w)+
    mass₂ (v'-v)/2*pair₂ v w)]

/-- Projection commutes with the coefficients used in the two-level test. -/
theorem lower_combo (n : ℕ) (s x y : ℝ) (u₁ u₂ : ℕ → ℝ × ℝ) :
    lower n s (x • u₁+y • u₂) = x • lower n s u₁+y • lower n s u₂ := by
  funext i
  simp only [lower,pair₂,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
