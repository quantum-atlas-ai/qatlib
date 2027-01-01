/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rationalizing the exact minimized one-spin energy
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

/-- Quartic form obtained after multiplying the differences from both local levels. -/
def quarticForm (t r a b : ℝ) :=
  (r*(a^2+b^2)-a*b)^2+t*a^2*(r*(a^2+b^2)-a*b)-(a^2+b^2)^2/4

/-- Reference value of the minimized potential in physical energy units. -/
def bottom (s r : ℝ) := (1-s)*(1-r)

/-- Conjugate energy difference multiplying the lower-level difference. -/
def conjugate (s u r : ℝ) := valley s u-bottom s r+radial s u

/-- Rationalization before inserting either minimizing coordinate. -/
theorem discriminant (hs : s < 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (r : ℝ) :
    (valley s u-bottom s r)*conjugate s u r =
      (1-s)^2 * quarticForm (s/(1-s)) r (√u) (√(1-u)) := by
  have hc := sub_pos.mpr hs
  have ht : span u = √u*√(1-u) := sqrt_mul hu.1 _
  rw [quarticForm,sq_sqrt hu.1,sq_sqrt (sub_nonneg.mpr hu.2),← ht,
    add_sub_cancel]
  rw [conjugate,valley,bottom]
  have he : (1-s)*(s/(1-s)) = s := mul_div_cancel₀ _ hc.ne'
  linarith only [radial_sq s u,congrArg (fun t => (1-s)*u*(r-span u)*t) he]

/-- A positive lower bound for the conjugate energy throughout the path. -/
theorem conjugate_pos (hs : s ∈ Set.Ico (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hr : 1/2 ≤ r) : 0 < conjugate s u r := by
  have hc := sub_pos.mpr hs.2
  have hh := mul_nonneg hc.le (sub_nonneg.mpr ((span_le hu).trans hr))
  unfold conjugate valley bottom
  linarith only [hc,hh,mul_nonneg hs.1 hu.1,radial_lower s u]

/-- The symmetric-phase reference lies above half. -/
theorem Single.value (h : Single s z) : 1/2 ≤ symmetricValue z := by
  have hz := h.pos
  rw [symmetricValue,le_div_iff₀ (by positivity)]
  have hl := root_bracket.1.trans_le h.floor
  linarith only [pow_nonneg hz.le 3,hl,
    mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr h.top)]

/-- The sum of the cotangents is at most one. -/
theorem Twin.total (h : Twin s x y) : x+y ≤ 1 := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  apply (sq_le_sq₀ (add_pos hx hy).le zero_le_one).mp
  linarith only [h.circle,sq_nonneg (x*y)]

/-- The split-phase reference lies above half. -/
theorem Twin.value (h : Twin s x y) : 1/2 ≤ splitValue x y := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  rw [splitValue,le_div_iff₀ (by positivity)]
  linarith only [mul_pos hx hy,h.total]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
