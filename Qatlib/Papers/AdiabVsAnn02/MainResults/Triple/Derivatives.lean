/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Interior
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Derivatives of the kinetic profile in the interior of the weight interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

private theorem rad (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x : ℝ => √(x*(1-x))) ((1-2*u)/(2*√(u*(1-u)))) u := by
  have h : HasDerivAt (fun x : ℝ => x*(1-x)) (1-2*u) u := by
    convert (hasDerivAt_id' u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u))
      using 1
    simp only [Pi.sub_apply]
    ring
  exact h.sqrt (mul_pos hu.1 (sub_pos.mpr hu.2)).ne'

/-- Second derivative of the kinetic profile. -/
def curvature (u : ℝ) := 1/(√(u*(1-u)))^3

/-- Third derivative of the kinetic profile. -/
def third (u : ℝ) := 3*(2*u-1)/(2*(√(u*(1-u)))^5)

/-- Computation of the kinetic curvature. -/
theorem curvature_eq (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt slope (curvature u) u := by
  have hp := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hh : 0 < √(u*(1-u)) := Real.sqrt_pos.mpr hp
  have hl : HasDerivAt (fun x : ℝ => 1-2*x) (0-2*1) u :=
    (hasDerivAt_const _ _).sub ((hasDerivAt_id' _).const_mul _)
  have hd := hl.div ((rad hu).const_mul 2) (show 2*√(u*(1-u)) ≠ 0 by positivity)
  unfold slope curvature
  convert! (hd.const_mul 4).neg using 1
  field_simp
  linarith only [sq_sqrt hp.le]

/-- Computation of the third kinetic derivative. -/
theorem third_eq (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt curvature (third u) u := by
  have hp := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hh : 0 < √(u*(1-u)) := Real.sqrt_pos.mpr hp
  have hd := (hasDerivAt_const u (1:ℝ)).div ((rad hu).pow 3)
    (show (√(u*(1-u)))^3 ≠ 0 by positivity)
  unfold curvature third
  convert! hd using 1
  norm_num
  field_simp
  ring

/-- First derivative of the full potential in the open interval. -/
def V₁ (q : ℕ) (s u : ℝ) := (1-s)*slope u+s*grad q u

/-- Second derivative of the full potential. -/
def V₂ (q : ℕ) (s u : ℝ) :=
  (1-s)*curvature u+s*(24*q*u-16*q+8-16*u)

/-- Third derivative of the full potential. -/
def V₃ (q : ℕ) (s u : ℝ) := (1-s)*third u+s*(24*q-16)

/-- First derivative of the full potential. -/
theorem V₁_eq (q : ℕ) (s : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (V q s) (V₁ q s u) u :=
  ((kinetic_derivative hu).const_mul (1-s)).add ((hasDerivAt_gSym q u).const_mul s)

/-- Second derivative of the full potential. -/
theorem V₂_eq (q : ℕ) (s : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (V₁ q s) (V₂ q s u) u :=
  ((curvature_eq hu).const_mul (1-s)).add ((hasDerivAt_gSym_deriv q u).const_mul s)

/-- The cubic contribution has constant third derivative. -/
theorem V₃_eq (q : ℕ) (s : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (V₂ q s) (V₃ q s u) u := by
  have h : HasDerivAt (fun x : ℝ => 24*q*x-16*q+8-16*x) (24*q-16:ℝ) u := by
    convert! ((((hasDerivAt_id' u).const_mul (24*(q:ℝ))).sub_const (16*(q:ℝ))).add_const
      8).sub ((hasDerivAt_id' u).const_mul 16) using 1
    ring
  exact ((third_eq hu).const_mul (1-s)).add (h.const_mul s)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
