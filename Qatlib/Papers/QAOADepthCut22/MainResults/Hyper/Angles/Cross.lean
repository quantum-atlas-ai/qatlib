/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Row
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polarization of the real graph readout

A mixed readout of the previous column and the current row captures
the sine component. Together with the two ordinary readouts this avoids
evaluating the recurrence afresh at auxiliary terminal angles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Real Hyper.Padding

namespace Terminal

variable {p : ℕ}

/-- Symmetric cross term in the center-row readout. -/
def mixed (γ : Fin p → ℝ) (u v : Fin p → ℂ) :=
  ∑ i, -γ i * ((u i).re * (v i).im + (u i).im * (v i).re)

/-- With the same row twice, the ordinary coefficient is recovered. -/
theorem read (β γ : Fin p → ℝ) :
    mixed γ (row β γ) (row β γ) = (nuPInf β γ).re := by
  rw [estimate_eq,estimate,mixed]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [center_eq,row]
  ring

variable (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ)

/-- Relation between the coefficient at π/8 and the two rows at 0 and π/4. -/
theorem mid :
    mixed γ (row (append β 0) γ) (row (append β (π/4)) γ) = (vector β γ).im := by
  simp only [vector,offset,score,← read,mixed,← Finset.sum_add_distrib,Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_eq β γ (π/8) i,show 2 * (π/8) = π/4 by ring,Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  let x := row (append β 0) γ i
  let y := row (append β (π/4)) γ i
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination γ i * (x.re+y.re)*(x.im+y.im)/2 * he

/-- The observed mixed term at a supplied terminal angle. -/
theorem cross (θ : ℝ) :
    mixed γ (row (append β 0) γ) (row (append β θ) γ) =
      Real.cos (2*θ) * score β γ 0 + Real.sin (2*θ) * (vector β γ).im := by
  rw [← mid,score,← read]
  simp only [mixed,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_eq β γ θ i]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
