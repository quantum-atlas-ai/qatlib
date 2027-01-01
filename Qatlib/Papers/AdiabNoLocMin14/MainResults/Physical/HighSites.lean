/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.DiagonalWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two low sites and a common high energy on all other vertices

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

/-- The fixed low pair has energies zero and one. All other sites have energy a. -/
def heights (x y : V) (a : ℝ) (i : V) :=
  if i = x then (0:ℝ) else if i = y then 1 else a

/-- Diagonal observable for membership in the low pair. -/
def mask (x y : V) (i : V) : ℝ :=
  (if i = x then 1 else 0)+(if i = y then 1 else 0)

omit [Fintype V] in
/-- The two low sites have total mask height one at each member. -/
theorem mask_box (h : x ≠ y) (i : V) : mask x y i ∈ Icc (0:ℝ) 1 := by
  by_cases hx : i = x
  · subst i
    simp [mask,h]
  by_cases hy : i = y <;> simp [mask,hx,hy,h.symm]

/-- Exactly two out of the N sites start in the selected part. -/
theorem count (x y : V) : ∑ i, mask x y i = 2 := by
  simp [mask,Finset.sum_add_distrib]
  norm_num

omit [Fintype V] in
/-- Terminal separation of one in the original energy units. -/
theorem separation_one (x y : V) (ha : 1 ≤ a) : AtLeast (heights x y a) x 1 := by
  intro i hi
  rw [heights,ite_eq_left rfl,zero_add,heights,ite_eq_right hi]
  split <;> first | exact le_rfl | exact ha

omit [Fintype V] in
/-- The site at energy one is distinct from the optimum. -/
theorem next_site (h : x ≠ y) (a : ℝ) : heights x y a y = heights x y a x+1 := by
  simp [heights,h.symm]

omit [Fintype V] in
/-- The potential on each site lies between two explicit indicator multiples. -/
theorem bounds (h : x ≠ y) (ha : 1 ≤ a) (i : V) :
    a*(1-mask x y i) ≤ heights x y a i ∧
    heights x y a i ≤ a*(1-(if i=x then 1 else 0)) := by
  by_cases hx : i=x
  · subst i
    simp [mask,heights,h]
  by_cases hy : i=y
  · subst i
    simp [mask,heights,h.symm,ha]
  simp [mask,heights,hx,hy]

omit [DecidableEq V] in
/-- A normalized vector turns the complement of a mask into complementary probability. -/
theorem complement_mass (hv : ‖v‖ = 1) (f : V → ℝ) (a : ℝ) :
    ∑ i, a*(1-f i)*‖v i‖^2 = a*(1-∑ i, f i*‖v i‖^2) := by
  have h : ∑ i, ‖v i‖^2 = 1 := by rw [← EuclideanSpace.norm_sq_eq,hv,one_pow]
  simp only [mul_assoc,sub_mul,one_mul,← Finset.mul_sum,Finset.sum_sub_distrib,h]

/-- Lower estimate of the potential expectation at an intermediate state. -/
theorem low_mass (h : x ≠ y) (ha : 1 ≤ a) (hv : ‖v‖ = 1) :
    a*(1-value (lift (diagonal (mask x y))) v) ≤
      value (lift (diagonal (heights x y a))) v := by
  rw [weighted,weighted,← complement_mass hv]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (bounds h ha i).1 (sq_nonneg _)

/-- A large final potential expectation excludes large target probability. -/
theorem high_mass (h : x ≠ y) (ha : 1 ≤ a) (hv : ‖v‖ = 1) :
    value (lift (diagonal (heights x y a))) v ≤ a*(1-‖v x‖^2) := by
  let f := fun i : V => if i = x then (1:ℝ) else 0
  have he : ‖v x‖^2 = ∑ i, f i*‖v i‖^2 := by simp [f]
  rw [weighted,he,← complement_mass hv]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (bounds h ha i).2 (sq_nonneg _)

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
