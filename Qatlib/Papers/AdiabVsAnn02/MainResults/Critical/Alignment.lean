/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Wells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local field alignment at both minimizing locations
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

/-- The stationary single-spin equation for the two probabilities. -/
def Align (s a b : ℝ) := (1-s)*(1-2*b) = 2*s*a*span b

/-- Form of the stationary equation in cotangent coordinates. -/
theorem align_of_roots (hy : 0 ≤ y)
    (h : (1-s)*(1-y^2)*(1+x^2) = 2*s*y*x^2) : Align s (home x) (home y) := by
  unfold Align
  rw [span_home hy,home,home]
  field_simp
  linarith only [h]

/-- Both stationary fields are aligned at the symmetric minimum. -/
theorem Single.align (h : Single s z) : Align s (home z) (home z) := by
  apply align_of_roots h.pos.le
  have hh := congrArg (fun t => (1-s)*t) h.equation
  have he : (1-s)*(s/(1-s)) = s := mul_div_cancel₀ _ (sub_pos.mpr h.time.2).ne'
  linarith only [hh,congrArg (fun t => z^3*t) he]

/-- At the exchanged minima the field at either spin is controlled by the other spin. -/
theorem Twin.align (h : Twin s x y) :
    Align s (home x) (home y) ∧ Align s (home y) (home x) := by
  have he := congrArg (fun t => (1-s)*t) h.circle
  constructor
  · apply align_of_roots (h.pos.le.trans h.order)
    linarith only [he,congrArg (fun t => x*t) h.equation]
  apply align_of_roots h.pos.le
  linarith only [he,congrArg (fun t => y*t) h.equation]

/-- Local splitting times twice the transverse span equals the applied field. -/
theorem Align.splitting (h : Align s a b) (hs : s < 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    2*radial s a*span b = 1-s := by
  have hr := span_pos hb
  have hc := sub_pos.mpr hs
  have hd := hc.trans_le (radial_lower s a)
  apply (sq_eq_sq₀ (by positivity : 0 ≤ 2*radial s a*span b) hc.le).mp
  have he := congrArg (fun t : ℝ => t^2) h
  rw [mul_pow,mul_pow,radial_sq]
  linarith only [he,congrArg (fun t => (1-s)^2*t) (span_sq (Set.Ioo_subset_Icc_self hb))]

/-- The normalized longitudinal bias determines the conjugate well position. -/
theorem Align.bias_eq (h : Align s a b) (hs : s < 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    bias s a = 1-2*b := by
  have hr := span_pos hb
  have hd := (sub_pos.mpr hs).trans_le (radial_lower s a)
  rw [bias,div_eq_iff hd.ne']
  have he := h.splitting hs hb
  apply mul_right_cancel₀ hr.ne'
  unfold Align at h
  linarith only [h,congrArg (fun t => (1-2*b)*t) he]

/-- The order-one finite correction lifts the exchanged degeneracy
by three halves of the path parameter times the separation. -/
theorem Twin.lift (h : Twin s x y) :
    shift s (home y)-shift s (home x) = (3*s/2)*(home y-home x) := by
  rw [shift,shift,h.align.2.bias_eq h.stop (home_open h.pos),
    h.align.1.bias_eq h.stop (home_open (h.pos.trans_le h.order))]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
