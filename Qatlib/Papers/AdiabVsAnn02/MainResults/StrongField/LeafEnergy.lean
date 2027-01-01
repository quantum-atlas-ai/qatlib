/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Compressed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact ordinary-bit energies after the collective change of coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- The rotated expectation of twice the transverse spin. -/
theorem leaf_X (n : ℕ) (x : ℕ → ℝ) :
    2*mean (F.leafVec n x) (spinSx n) =
      F.r*(∑ j ∈ range (n+1), ((n:ℝ)-2*j)*(x j)^2) +
      F.P*(2*∑ j ∈ range n, edge n j*x j*x (j+1)) := by
  have h : F.leafVec n x ⬝ᵥ hop (F.leafVec n x) = 2*mean (F.leafVec n x) (spinSx n) := by
    rw [hop,dotProduct_smul]
    rfl
  rw [← h,leafVec,turn_X F.leaf_axis F.r_pos.le F.leaf_unit,turn_dot F.leaf_axis,
    dotProduct_add,dotProduct_smul,dotProduct_smul,clip_polar,clip_hop]
  rfl

/-- The rotated expectation of twice the longitudinal spin. -/
theorem leaf_Z (n : ℕ) (x : ℕ → ℝ) :
    F.leafVec n x ⬝ᵥ polar (F.leafVec n x) =
      -F.P*(∑ j ∈ range (n+1), ((n:ℝ)-2*j)*(x j)^2) +
      F.r*(2*∑ j ∈ range n, edge n j*x j*x (j+1)) := by
  rw [leafVec,turn_Z F.leaf_axis F.r_pos.le F.leaf_unit,turn_dot F.leaf_axis,
    dotProduct_add,dotProduct_smul,dotProduct_smul,clip_polar,clip_hop]
  rfl

/-- Energy in the ordinary-bit driver including its scalar shift. -/
theorem leaf_driver (n : ℕ) (x : ℕ → ℝ) :
    mean (F.leafVec n x) (unitDriver n) =
      (∑ j ∈ range (n+1), ((n:ℝ)-F.r*(n-2*j))/2*(x j)^2) -
      F.P*∑ j ∈ range n, edge n j*x j*x (j+1) := by
  rw [Inertia.driver,F.leaf_mass]
  have he : (∑ j ∈ range (n+1), ((n:ℝ)-F.r*(n-2*j))/2*(x j)^2) =
      (n:ℝ)/2*mass n x-F.r/2*(∑ j ∈ range (n+1), ((n:ℝ)-2*j)*(x j)^2) := by
    rw [mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith only [he,F.leaf_X n x]

/-- The on-branch cost counts missing leaves, so the rotated observable
contains the positive transverse edge term. -/
theorem leaf_cost (n : ℕ) (x : ℕ → ℝ) :
    (∑ i : Fin (n+1), (F.leafVec n x i)^2*((n:ℝ)-i.val)) =
      (∑ j ∈ range (n+1), ((n:ℝ)*(1-F.P)/2+F.P*j)*(x j)^2) +
      F.r*∑ j ∈ range n, edge n j*x j*x (j+1) := by
  have h₁ : (∑ i : Fin (n+1), (F.leafVec n x i)^2*((n:ℝ)-i.val)) =
      (n:ℝ)/2*Inertia.mass (F.leafVec n x)+
      (F.leafVec n x ⬝ᵥ polar (F.leafVec n x))/2 := by
    rw [Inertia.mass,mul_sum,dotProduct,sum_div,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold polar; ring
  have h₂ : (∑ j ∈ range (n+1), ((n:ℝ)*(1-F.P)/2+F.P*j)*(x j)^2) =
      (n:ℝ)/2*mass n x-F.P/2*(∑ j ∈ range (n+1), ((n:ℝ)-2*j)*(x j)^2) := by
    rw [mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h₁,F.leaf_mass,F.leaf_Z,h₂]
  ring

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
