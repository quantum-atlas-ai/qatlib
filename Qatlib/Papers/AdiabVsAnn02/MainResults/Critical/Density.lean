/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Displacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Potential differences in the physical weight coordinate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open Bifurcation
variable {x : ℝ}

/-- Smooth multiplier of the two squared displacements in the split phase. -/
def doubleScale (s x y u : ℝ) :=
  (1-s)*splitK s x y*factor u x^2*factor u y^2/conjugate s u (splitValue x y)

/-- Smooth multiplier of the fourth power in the symmetric phase. -/
def quarticScale (s z u : ℝ) :=
  (1-s)^2*fourth z*factor u z^4/conjugate s u (symmetricValue z)

/-- Smooth multiplier of stiffness times the squared displacement. -/
def quadraticScale (s z u : ℝ) :=
  (1-s)^2*second z (√u) (√(1-u))*factor u z^2/conjugate s u (symmetricValue z)

/-- The split potential in the physical coordinate, valid even when the wells coincide. -/
theorem Twin.difference (h : Twin s x y) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    valley s u-valley s (home x) =
      doubleScale s x y u*(u-home x)^2*(u-home y)^2 := by
  have hp := conjugate_pos h.time hu h.value
  rw [h.minima.1,doubleScale,div_mul_eq_mul_div,div_mul_eq_mul_div,
    eq_div_iff hp.ne',h.form hu,distance hu h.pos,distance hu (h.pos.trans_le h.order)]
  ring

/-- The unsplit potential has uniformly separated quartic and quadratic coefficients. -/
theorem Single.difference (h : Single s z) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    valley s u-valley s (home z) =
      quarticScale s z u*(u-home z)^4+
      quadraticScale s z u*stiffness z*(u-home z)^2 := by
  have hp := conjugate_pos h.time hu h.value
  rw [h.minimum,quarticScale,quadraticScale]
  have hh := h.form hu
  rw [distance hu h.pos] at hh
  field_simp
  linarith only [hh]

/-- A quantitative upper bound with room for a localized variational test. -/
theorem Twin.local_scale (h : Twin s x y) (hd : home y-home x ≤ 1/8) :
    doubleScale s x y (home x) ≤ 6*s := by
  have hs := h.time.1
  have hc := sub_pos.mpr h.stop
  have he := h.factors hd
  have ht := mul_le_mul (mul_le_mul h.coefficient he.1 (sq_nonneg _) (by positivity))
    he.2 (sq_nonneg _) (by positivity)
  rw [doubleScale,conjugate,h.minima.1,sub_self,zero_add,
    div_le_iff₀ (hc.trans_le (radial_lower _ _))]
  linarith only [mul_le_mul_of_nonneg_left ht hc.le,
    mul_le_mul_of_nonneg_left (radial_lower s (home x)) hs,mul_nonneg hc.le hs]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
