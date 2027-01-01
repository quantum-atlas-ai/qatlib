/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The extra leaves alter just the central row of the path equation

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ} {r E s a : ℝ}

namespace Broom

open SimpleGraph

variable {ψ : Sites k → ℝ}

/-- Potential of the rescaled interpolation. -/
def field (r : ℝ) (i : Sites k) := r*cost i

/-- Restrict amplitudes to the handle. -/
def trace (ψ : Sites k → ℝ) (i : Fin (k+1)) := ψ (rod i)

/-- The added star contributes k at the center and zero elsewhere. -/
theorem degree (i : Fin (k+1)) :
    ((graph k).degree (rod i):ℝ) = ((pathGraph (k+1)).degree i:ℝ)+
      if i=0 then (k:ℝ) else 0 := by
  rw [← card_neighborFinset_eq_degree,neighbors_rod,Finset.card_disjSum,
    card_neighborFinset_eq_degree]
  by_cases h : i=0 <;> simp [h]

/-- The extra row sum is the sum of all leaf values, only at site zero. -/
theorem row (ψ : Sites k → ℝ) (i : Fin (k+1)) :
    (∑ j ∈ (graph k).neighborFinset (rod i), ψ j) =
      (∑ j ∈ (pathGraph (k+1)).neighborFinset i, trace ψ j) +
      if i=0 then (∑ j, ψ (leaf j)) else 0 := by
  rw [neighbors_rod,Finset.sum_disjSum]
  by_cases h : i=0 <;> simp [trace,rod,leaf,h]

/-- Each fixed leaf is coupled just to the center. -/
theorem at_leaf (he : IsEigenstate (graph k) (field r) ψ E) (j : Fin k) :
    (1+2*r-E)*ψ (leaf j) = ψ (rod 0) := by
  have hh := site_eq he (leaf j)
  rw [← card_neighborFinset_eq_degree,neighbors_leaf,Finset.card_singleton,
    Finset.sum_singleton,Nat.cast_one,field,cost,mul_comm r] at hh
  exact hh

/-- Away from site zero all positive handle sites satisfy a common second-difference equation. -/
theorem on_rod (he : IsEigenstate (graph k) (field r) ψ E)
    (i : Fin (k+1)) (hi : i ≠ 0) :
    deltaSq (pathGraph (k+1)) (trace ψ) i = (r-E)*trace ψ i := by
  have h := site_eq he (rod i)
  rw [degree,row,ite_eq_right hi,ite_eq_right hi,add_zero,add_zero,field,cost,
    ite_eq_right hi,mul_one] at h
  rw [deltaSq,Qatlib.Concepts.GraphLaplacian.LaplacianPsd.degree_eq_mathlib,← h,trace]
  ring

/-- A positive eigenvector lies strictly below the largest shifted cost for r > 0. -/
theorem energy_lt (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) : E < 2*r := by
  have hf : (∑ i : Sites k, field r i) < ∑ _ : Sites k, 2*r := by
    apply Finset.sum_lt_sum
    · rintro (i|j) _
      · rw [field,cost]
        split <;> linarith
      · rw [field,cost,mul_comm]
    · exact ⟨rod 0,Finset.mem_univ _,by rw [field,cost,ite_eq_left rfl]; linarith⟩
  have h := trial (graph_real (graph k) (field r)) 1
  change level (graph k) (field r)*(1 ⬝ᵥ (1 : Sites k → ℝ)) ≤ _ at h
  rw [← lowest_of_pos he hp,qform,hamiltonian,add_mulVec,dotProduct_add] at h
  have hz : (graph k).lapMatrix ℝ *ᵥ 1 = 0 := by
    funext i
    simp [SimpleGraph.lapMatrix_mulVec_apply]
  rw [hz,dotProduct_zero,zero_add] at h
  simp only [dotProduct,Pi.one_apply,one_mul,mulVec_diagonal,mul_one,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h hf
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (Fintype.card (Sites k)))
  linarith only [h,hf]

/-- All the leaves are strictly lower in amplitude than the center until the terminal time. -/
theorem leaf_small (he : IsEigenstate (graph k) (field r) ψ E)
    (hp : ∀ i, 0 < ψ i) (hr : 0 < r) (j : Fin k) : ψ (leaf j) < ψ (rod 0) := by
  rw [← at_leaf he j]
  exact lt_mul_of_one_lt_left (hp _) (by linarith [energy_lt he hp hr])

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
