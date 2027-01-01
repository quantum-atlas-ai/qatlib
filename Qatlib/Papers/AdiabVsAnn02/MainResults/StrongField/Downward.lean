/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Ladders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collecting the diagonal and edge terms of a downward shift
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- Three-coordinate quadratic form with one independent coefficient for
each diagonal and each pair of coordinates. -/
def triple (a b c l k e U V W : ℝ) :=
  a*U^2 + b*V^2 + c*W^2 + 2*l*U*W + 2*k*U*V + 2*e*V*W

/-- Contributions involving one leaf excitation level. -/
def layerPart (a c l x y : ℝ) := a*x^2+c*y^2+2*l*x*y

/-- Terms arising from one choice of coefficients in the downward direction. -/
theorem lower_expand (n : ℕ) (x y : ℕ → ℝ) (a b c l k e : ℝ) :
    lowerSum n (triple a b c l k e) x y =
      (∑ j ∈ range (n+1), ((j:ℝ)*layerPart a c l (x j) (y j)+
        ((n:ℝ)-j)*b*(y j)^2)) +
      ∑ j ∈ range n, 2*edge n j*(k*x (j+1)*y j+e*y (j+1)*y j) := by
  have h₁ : ∑ j ∈ range (n+1), (j:ℝ)*layerPart a c l (x j) (y j) =
      ∑ j ∈ range n, ((j:ℝ)+1)*layerPart a c l (x (j+1)) (y (j+1)) := by
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
    simp only [Nat.cast_add,Nat.cast_one]
  have h₂ : ∑ j ∈ range (n+1), ((n:ℝ)-j)*b*(y j)^2 =
      ∑ j ∈ range n, ((n:ℝ)-j)*b*(y j)^2 := by
    rw [sum_range_succ,sub_self,zero_mul,zero_mul,add_zero]
  rw [sum_add_distrib,h₁,h₂,← sum_add_distrib,← sum_add_distrib,lowerSum]
  refine sum_congr rfl fun j hj => ?_
  have h := (mem_range.mp hj).le
  rw [lowerAt,triple,layerPart,edge_eq h]
  have hs := level_sq (j+1)
  have ht := level_sq (n-j)
  rw [Nat.cast_add,Nat.cast_one] at hs
  rw [Nat.cast_sub h] at ht
  linarith only [congrArg (· * (x (j+1))^2 * a) hs,congrArg (· * (y (j+1))^2 * c) hs,
    congrArg (· * (y j)^2 * b) ht,congrArg (· * x (j+1) * y (j+1) * l) hs]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
