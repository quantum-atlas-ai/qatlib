/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Downward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collecting an upward shift with both boundary contributions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

private def cross (n : ℕ) (x y : ℕ → ℝ) (k e : ℝ) (j : ℕ) :=
  2*(level j*level (n+1-j))*(k*x (j-1)*y j+e*y (j-1)*y j)

private theorem cross_eq (n : ℕ) (x y : ℕ → ℝ) (k e : ℝ) :
    ∑ j ∈ range (n+2), cross n x y k e j =
      ∑ j ∈ range n, 2*edge n j*(k*x j*y (j+1)+e*y j*y (j+1)) := by
  rw [sum_range_succ,sum_range_succ']
  have h₀ : cross n x y k e 0 = 0 := by simp [cross,level]
  have h₁ : cross n x y k e (n+1) = 0 := by simp [cross,level]
  rw [h₀,h₁,add_zero,add_zero]
  exact sum_congr rfl fun j hj => by
    rw [cross,Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel,edge_eq (mem_range.mp hj).le]

/-- Both one-site diagonal coefficients gain one copy in the upward
direction. In the mixed term there is one copy of each ordinary edge. -/
theorem raise_expand (n : ℕ) (x y : ℕ → ℝ) (a b c l k e : ℝ) :
    raiseSum n (triple a b c l k e) x y =
      (∑ j ∈ range (n+1), (((j:ℝ)+1)*layerPart a c l (x j) (y j)+
        ((n:ℝ)+1-j)*b*(y j)^2)) +
      ∑ j ∈ range n, 2*edge n j*(k*x j*y (j+1)+e*y j*y (j+1)) := by
  have h₁ : ∑ j ∈ range (n+2), (j:ℝ)*layerPart a c l (x (j-1)) (y (j-1)) =
      ∑ j ∈ range (n+1), ((j:ℝ)+1)*layerPart a c l (x j) (y j) := by
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  have h₂ : ∑ j ∈ range (n+2), ((n:ℝ)+1-j)*b*(y j)^2 =
      ∑ j ∈ range (n+1), ((n:ℝ)+1-j)*b*(y j)^2 := by
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,sub_self,zero_mul,zero_mul,add_zero]
  rw [sum_add_distrib,← h₁,← h₂,← cross_eq,← sum_add_distrib,← sum_add_distrib,raiseSum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [raiseAt,triple,layerPart,cross]
  have hs := level_sq j
  have ht := level_sq (n+1-j)
  rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at ht
  linarith only [congrArg (· * (x (j-1))^2 * a) hs,congrArg (· * (y (j-1))^2 * c) hs,
    congrArg (· * (y j)^2 * b) ht,congrArg (· * x (j-1) * y (j-1) * l) hs]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
