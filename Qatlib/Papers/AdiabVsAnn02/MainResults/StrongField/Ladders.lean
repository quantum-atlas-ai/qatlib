/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite excitation sums in the two shift directions

Indices run through the original n+1 symmetric layers. A separate
outer term at each endpoint of the upward shift is retained.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- Squared norm on the first n+1 entries. Values after n are irrelevant. -/
def mass (n : ℕ) (x : ℕ → ℝ) := ∑ j ∈ range (n+1), (x j)^2

/-- A nonnegative sum of squares. -/
theorem mass_nonneg (n : ℕ) (x : ℕ → ℝ) : 0 ≤ mass n x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Ground layer contributes to the norm. -/
theorem mass_zero (n : ℕ) (x : ℕ → ℝ) : (x 0)^2 ≤ mass n x :=
  single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega))

/-- Upward and downward excitation coefficients use this square root. -/
def level (j : ℕ) := √(j:ℝ)

/-- The square of a ladder coefficient is the excitation count. -/
theorem level_sq (j : ℕ) : level j^2 = j := Real.sq_sqrt (by positivity)

/-- The product of the two coefficients gives the transverse spin
edge with the spin convention in the original Hamiltonian. -/
theorem edge_eq (h : j ≤ n) : edge n j = level (j+1)*level (n-j) := by
  rw [edge,level,level,Nat.cast_sub h,Nat.cast_add,Nat.cast_one,sqrt_mul (by positivity)]

/-- Descending leaf contribution at index j. -/
def lowerAt (n : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (j : ℕ) :=
  g (level (j+1)*x (j+1)) (level (n-j)*y j) (level (j+1)*y (j+1))

/-- Ascending leaf contribution at index j, including possible endpoint terms. -/
def raiseAt (n : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (j : ℕ) :=
  g (level j*x (j-1)) (level (n+1-j)*y j) (level j*y (j-1))

/-- Sum over the downward transitions. -/
def lowerSum (n : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) :=
  ∑ j ∈ range n, lowerAt n g x y j

/-- Sum over the upward transitions with its two exterior terms. -/
def raiseSum (n : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) :=
  ∑ j ∈ range (n+2), raiseAt n g x y j

/-- The two root-excited coordinates in the downward contribution
give exactly n copies of the total root-excited mass. -/
theorem lower_mass (n : ℕ) (y : ℕ → ℝ) :
    ∑ j ∈ range n, ((level (n-j)*y j)^2+(level (j+1)*y (j+1))^2) = n*mass n y := by
  rw [sum_add_distrib]
  have ha : ∑ j ∈ range n, (level (n-j)*y j)^2 =
      ∑ j ∈ range (n+1), ((n:ℝ)-j)*(y j)^2 := by
    rw [sum_range_succ,sub_self,zero_mul,add_zero]
    exact sum_congr rfl fun j hj => by
      rw [mul_pow,level_sq,Nat.cast_sub (mem_range.mp hj).le]
  have hb : ∑ j ∈ range n, (level (j+1)*y (j+1))^2 =
      ∑ j ∈ range (n+1), (j:ℝ)*(y j)^2 := by
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
    exact sum_congr rfl fun j _ => by rw [mul_pow,level_sq]
  rw [ha,hb,← sum_add_distrib,mass,mul_sum]
  exact sum_congr rfl fun j _ => by ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
