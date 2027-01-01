/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Agreement
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching the formula printed in reference [13]

Section 4, Eq. (33) of arXiv:1910.08187v4 gives two separate sums
with a sum and a difference of the starred spins. Their cross terms
cancel. This check needs no distributional assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


variable (γ : Fin p → ℝ) (V : Edges p → ℂ)

/-- Restored spin at the positive index of the r-th bracket. -/
def positiveSpin (u : Edges p) (r : Fin p) := spin (path u (left r))
/-- Restored spin at the negative index of the r-th bracket. -/
def negativeSpin (u : Edges p) (r : Fin p) := spin (path u (right r))

/-- Product of the two separately accumulated brackets in Eq. (33). -/
def brackets (r : Fin p) :=
  (∑ u, (positiveSpin u r + negativeSpin u r) * V u) *
    ∑ v, (positiveSpin v r - negativeSpin v r) * V v

/-- The SK observable with the original order of summation. -/
def equation33 := Complex.I / 2 * ∑ r, (γ r : ℂ) * brackets V r

private theorem one_bracket (r : Fin p) :
    (γ r : ℂ) * brackets V r =
      ∑ u, ∑ v, (layer γ (path u) (path v) r : ℂ) * V u * V v := by
  let x := fun u => positiveSpin u r * V u
  let y := fun u => negativeSpin u r * V u
  have he : brackets V r = (∑ u, x u)^2 - (∑ v, y v)^2 := by
    simp only [brackets,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,x,y]
    ring
  rw [he,sq,sq,Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [layer,Complex.ofReal_mul,Complex.ofReal_sub,x,y,positiveSpin,negativeSpin]
  rw [← zz,← zz,zz_factor,zz_factor]
  ring

/-- The two-sum expression of Eq. (6.31) is exactly the product formula. -/
theorem equation33_eq : equation33 γ V = observable γ V := by
  simp only [equation33,one_bracket,observable,phase_eq,dot_layers,Complex.ofReal_sum,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The identification is valid for any implementation of the triangular recursion. -/
theorem equation33_value {β : Fin p → ℝ} (h : solves β γ V) :
    equation33 γ V = nuPInf β γ := by rw [equation33_eq,any_solution β γ h]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
