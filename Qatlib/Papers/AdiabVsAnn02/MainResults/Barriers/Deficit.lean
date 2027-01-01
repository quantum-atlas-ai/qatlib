/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Brackets
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact budget for the part below a quadratic barrier

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- Nodal deficit below height H at distance j steps from the pinned point. -/
def deficit (H K h : ℝ) (j : ℕ) := max 0 (H-K*h^2*(j:ℝ)^2)

/-- Untruncated first moments of the deficit reduce to one quadratic. -/
theorem triangle_sum (H K : ℝ) (m : ℕ) :
    (∑ j ∈ range (m+1), (j:ℝ)*(H-K*(j:ℝ)^2)) =
      H*(m*(m+1)/2:ℝ)-K*(m*(m+1)/2:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Truncating the negative terms still costs at most the maximum of the
quadratic. This estimate holds at every positive mesh size. -/
theorem deficit_sum (H h : ℝ) (hK : 0 ≤ K) (m : ℕ) :
    4*K*h^2*(∑ j ∈ range (m+1), (j:ℝ)*deficit H K h j) ≤ H^2 := by
  induction m with
  | zero => simpa using sq_nonneg H
  | succ m ih =>
    by_cases hx : H ≤ K*h^2*((m+1:ℕ):ℝ)^2
    · rw [sum_range_succ,deficit,max_eq_left (sub_nonpos.mpr hx),mul_zero,add_zero]
      exact ih
    have hx' : ∀ j ∈ range (m+1+1), deficit H K h j = H-K*h^2*(j:ℝ)^2 := by
      intro j hj
      have hl : (j:ℝ) ≤ ((m+1:ℕ):ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      rw [deficit,max_eq_right]
      exact sub_nonneg.mpr (le_trans (by gcongr) (not_le.mp hx).le)
    rw [sum_congr (rfl : range (m+1+1) = range (m+1+1)) (fun (j : ℕ) hj => congrArg (fun z : ℝ => (j:ℝ)*z) (hx' j hj)),
      triangle_sum H (K*h^2)]
    exact sub_nonneg.mp (by
      convert sq_nonneg (H-2*(K*h^2)*(((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+1)/2)) using 1
      ring)

/-- A sufficient kinetic budget, without taking a continuum limit. -/
theorem budget (hK : 0 < K) (hT : H^2 ≤ 4*K*kineticRate) (h : ℝ) (m : ℕ) :
    h^2*(∑ j ∈ range (m+1), (j:ℝ)*deficit H K h j) ≤ kineticRate := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*K by positivity)
  rw [← mul_assoc]
  exact (deficit_sum H h hK.le m).trans hT

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
