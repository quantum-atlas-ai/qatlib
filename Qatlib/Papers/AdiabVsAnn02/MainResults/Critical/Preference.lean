/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative branch selection outside the critical neighborhood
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

/-- The path coefficient exceeds four fifths throughout the split phase. -/
theorem Twin.time_lower (h : Twin s x y) : 4/5 ≤ s := by
  linarith only [critical_bracket.1,h.start]

/-- For separated minima the trial energy excess is uniformly smaller
than the order-one lift of the second minimum. -/
theorem Twin.margin (h : Twin s x y) (hd : 1/8 ≤ home y-home x) :
    radial s (home y)/2+1/200 ≤ (3*s/2)*(home y-home x) := by
  have ha := h.far hd
  have hf := h.align.2.bias_eq h.stop (home_open h.pos)
  have hr := (sub_pos.mpr h.stop).trans_le (radial_lower s (home y))
  rw [bias,div_eq_iff hr.ne'] at hf
  have ht : 73/100*radial s (home y) ≤ s*home y := by
    linarith only [hf,mul_le_mul_of_nonneg_right ha hr.le]
  linarith only [ht,mul_le_mul_of_nonneg_left hd h.time.1,
    mul_le_mul_of_nonneg_left ha h.time.1,h.time_lower]

/-- On the actual matrix the ground level stays strictly below the
lifted right-hand minimum, independently of size and distance to the terminal time. -/
theorem Twin.preferred (h : Twin s x y) (hd : 1/8 ≤ home y-home x)
    {v : Site n → ℝ} (hv : Ground (bushHLam n 1 s) v) :
    mean v (bushHLam n 1 s)+1/200 ≤ expanded n s (home y) := by
  have he := h.upper hv
  rw [expanded,h.minima.1] at he
  rw [expanded,h.minima.2]
  linarith only [he,h.margin hd,h.lift]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
