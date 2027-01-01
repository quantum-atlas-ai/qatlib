/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low-energy trial supported near the target

At a balanced ground state the two restrictions, scaled by the square
root of two, are unit vectors. The energy excess of either restriction
is at most the cost of changing the signs across the cut.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Real
variable {k : ℕ} {v : Site n → ℝ}

/-- Restriction to the larger set of weights below the cut. -/
def left (k : ℕ) (v : Site n → ℝ) (z : Site n) := if z.2.val ≤ k then √2*v z else 0

/-- Restriction to the high weights above the cut. -/
def right (k : ℕ) (v : Site n → ℝ) (z : Site n) := if z.2.val ≤ k then 0 else √2*v z

/-- After a balanced split both restrictions have norm one. -/
theorem split_unit (hv : ∑ z, (v z)^2 = 1) (hb : diff k v = 0) :
    (∑ z, (left k v z)^2) = 1 ∧ (∑ z, (right k v z)^2) = 1 := by
  have hl (z) : (left k v z)^2 = (v z)^2 + v z * turn k v z := by
    unfold left turn
    split
    · rw [mul_pow,sq_sqrt (by norm_num)]
      ring
    · ring
  have hr (z) : (right k v z)^2 = (v z)^2 - v z * turn k v z := by
    unfold right turn
    split
    · ring
    · rw [mul_pow,sq_sqrt (by norm_num)]
      ring
  have ho : ∑ z, v z * turn k v z = 0 := (turn_dot k v).trans hb
  simp only [hl,hr,sum_add_distrib,sum_sub_distrib,hv,ho,add_zero,sub_zero,and_self]

/-- The combined energy of the restrictions is that of the input
and the signed vector together, for every real matrix. -/
theorem split_mean (k : ℕ) (v : Site n → ℝ) (A : Matrix (Site n) (Site n) ℝ) :
    mean (left k v) A + mean (right k v) A = mean v A + mean (turn k v) A := by
  have hh (i j : Site n) :
      left k v i*(A i j*left k v j) + right k v i*(A i j*right k v j) =
        v i*(A i j*v j) + turn k v i*(A i j*turn k v j) := by
    have he : √2^2*(v i*A i j*v j) = 2*(v i*A i j*v j) := by rw [sq_sqrt (by norm_num)]
    by_cases hi : i.2.val ≤ k <;> by_cases hj : j.2.val ≤ k <;>
      simp only [left,right,turn,hi,hj,ite_true,ite_false] <;> linarith only [he]
  simp only [mean,mulVec,dotProduct,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hh i j

/-- A bound on the energy paid by the signed trial transfers directly
to the right restriction. -/
theorem split_right {A : Matrix (Site n) (Site n) ℝ} {r : ℝ} (hv : Ground A v)
    (hb : diff k v = 0) (he : mean (turn k v) A - mean v A ≤ r) :
    mean (right k v) A ≤ mean v A + r := by
  linarith only [he,split_mean k v A,hv.2 _ (split_unit hv.1 hb).1]

/-- A balanced state must have mean problem cost at least halfway
between one and the mean cost of the right restriction. -/
theorem split_cost (hk : k < n) (hv : ∑ z, (v z)^2 = 1) (hb : diff k v = 0) :
    1 + mean (right k v) (bushHP n) ≤ 2 * mean v (bushHP n) := by
  have hl : 1 ≤ mean (left k v) (bushHP n) := by
    rw [cost_mean,← (split_unit hv hb).1]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z.2.val ≤ k
    · exact le_mul_of_one_le_right (sq_nonneg _) (price_one _ (hz.trans_lt hk))
    · simp [left,hz]
  have he := split_mean k v (bushHP n)
  have ht : mean (turn k v) (bushHP n) = mean v (bushHP n) := by
    simp only [cost_mean,turn_sq]
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
