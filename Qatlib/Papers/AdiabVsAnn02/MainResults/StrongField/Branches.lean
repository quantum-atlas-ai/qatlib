/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.LeafEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical two-chain energies after rotating the ordinary bits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

private theorem leaf_diff (n : ℕ) (x y : ℕ → ℝ) :
    (∑ i, (F.leafVec n x i - F.leafVec n y i)^2) =
      ∑ j ∈ range (n+1), (x j-y j)^2 := by
  have h₁ := F.leaf_dot n x x
  have h₂ := F.leaf_dot n y y
  have h₃ := F.leaf_dot n x y
  unfold dotProduct at h₁ h₂ h₃
  simp only [sub_sq]
  simp only [sum_add_distrib,sum_sub_distrib,sq,mul_assoc,← mul_sum,h₁,h₂,h₃]

/-- Both driver branches retain the spin shift, and the root
difference has precisely the coefficient d(n+1)/2. -/
theorem branches_driver {v : Site n → ℝ} {u w : ℕ → ℝ}
    (h₀ : branch v 0 = F.leafVec n u) (h₁ : branch v 1 = F.leafVec n w) :
    mean v (bushH0Lam n d) =
      (∑ j ∈ range (n+1), (strength n d/2*(u j-w j)^2 +
        ((n:ℝ)-F.r*(n-2*j))/2*((u j)^2+(w j)^2))) -
      F.P*∑ j ∈ range n, edge n j*(u j*u (j+1)+w j*w (j+1)) := by
  rw [driver_mean]
  have hh : (∑ i, (v (0,i)-v (1,i))^2) = ∑ j ∈ range (n+1), (u j-w j)^2 := by
    change (∑ i, (branch v 0 i - branch v 1 i)^2) = _
    rw [h₀,h₁,F.leaf_diff]
  rw [hh,h₀,h₁,F.leaf_driver,F.leaf_driver]
  simp only [mul_add,sum_add_distrib,← mul_sum,mul_assoc]
  ring

/-- Both physical problem costs with the unit off-branch term intact. -/
theorem branches_cost {v : Site n → ℝ} {u w : ℕ → ℝ}
    (h₀ : branch v 0 = F.leafVec n u) (h₁ : branch v 1 = F.leafVec n w) :
    mean v (bushHP n) =
      (∑ j ∈ range (n+1), (((n:ℝ)*(1-F.P)/2+F.P*j)*(u j)^2+(w j)^2)) +
      F.r*∑ j ∈ range n, edge n j*u j*u (j+1) := by
  rw [cost_mean,Fintype.sum_prod_type,Fin.sum_univ_two]
  change (∑ i, (branch v 0 i)^2*((n:ℝ)-i.val)) + (∑ i, (branch v 1 i)^2*1) = _
  simp only [h₀,h₁,mul_one]
  change (∑ i, (F.leafVec n u i)^2*((n:ℝ)-i.val)) + Inertia.mass (F.leafVec n w) = _
  rw [F.leaf_cost,F.leaf_mass,mass,sum_add_distrib]
  ring

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
