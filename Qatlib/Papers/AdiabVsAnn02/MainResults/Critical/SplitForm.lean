/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SingleForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact two-square decomposition in the split phase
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

/-- The coefficient left after removing one factor of the transverse field.
Unlike the ratio parameter it stays finite as the field tends to zero. -/
def splitK (s x y : ℝ) := s*(1+x*y)/(2*(x+y)^3)

private theorem split_quartic (hu : 0 < u) (hv : 0 < v) (he : u^2+v^2 = 1) (a b : ℝ) :
    quarticForm (u/v) ((1+v)/(2*u)) a b =
      (1+v)/(2*u^2*v)*(a^2-u*a*b+v*b^2)^2 := by
  calc
    _ = (1+v)/(2*u^2*v)*(a^2-u*a*b+v*b^2)^2 +
        (u^2+v^2-1)*(a^4*v+2*a^4-4*a^3*b*u+2*a^2*b^2*v-b^4*v)/(4*u^2*v) := by
      unfold quarticForm
      field_simp
      ring
    _ = _ := by rw [he,sub_self,zero_mul,zero_div,add_zero]

/-- The two factors correspond exactly to the two exchanged minima. -/
theorem Twin.quartic (h : Twin s x y) (a b : ℝ) :
    (1-s)^2 * quarticForm (s/(1-s)) (splitValue x y) a b =
      (1-s)*splitK s x y*(a-x*b)^2*(a-y*b)^2 := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  have hc := sub_pos.mpr h.stop
  have ht : s/(1-s) = (x+y)/(x*y) := by
    rw [div_eq_div_iff hc.ne' (mul_pos hx hy).ne']
    linarith only [h.equation]
  rw [ht,splitValue,split_quartic (add_pos hx hy) (mul_pos hx hy) h.circle,
    show a^2-(x+y)*a*b+x*y*b^2 = (a-x*b)*(a-y*b) by ring,mul_pow]
  have he : (1-s)^2*((1+x*y)/(2*(x+y)^2*(x*y))) = (1-s)*splitK s x y := by
    rw [splitK]
    field_simp
    linarith only [h.equation]
  rw [← mul_assoc,he,mul_assoc _ ((a-x*b)^2)]

/-- Exact potential identity including the factor that vanishes at the terminal time. -/
theorem Twin.form (h : Twin s x y) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (valley s u-bottom s (splitValue x y))*conjugate s u (splitValue x y) =
      (1-s)*splitK s x y*dev u x^2*dev u y^2 := by
  rw [discriminant h.stop hu,h.quartic,dev,dev]

/-- Exact unsplit identity in the same physical normalization. -/
theorem Single.form (h : Single s z) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (valley s u-bottom s (symmetricValue z))*conjugate s u (symmetricValue z) =
      (1-s)^2*dev u z^2*(fourth z*dev u z^2+stiffness z*second z (√u) (√(1-u))) := by
  rw [discriminant h.time.2 hu,h.quartic,dev,← mul_assoc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
