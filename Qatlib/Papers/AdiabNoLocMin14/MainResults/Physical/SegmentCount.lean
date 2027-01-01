/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainRoutes
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A reflected-index calculation of the endpoint distance budget

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ} {i j k z : Fin n} {ψ W : Fin n → ℝ} {a E : ℝ}

namespace Segment

open SimpleGraph Canonical

/-- The distance to j plus the distance to its reflection is at most n − 1. -/
theorem reflected (i j : Fin n) :
    (length i j:ℝ) + length i (Fin.revPerm j) ≤ (n:ℝ)-1 := by
  have h : length i j + length i (Fin.revPerm j)+1 ≤ n := by
    change j.val-i.val+(i.val-j.val) + ((n-(j.val+1)-i.val)+(i.val-(n-(j.val+1))))+1 ≤ n
    omega
  exact le_sub_iff_add_le.mpr (by exact_mod_cast h)

/-- For each fixed endpoint the total distance is at most the triangular number. -/
theorem triangular (i : Fin n) :
    2*(∑ j, (length i j:ℝ)) ≤ (n:ℝ)*(n-1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => reflected i j
  have he := Equiv.sum_comp Fin.revPerm (fun j => (length i j:ℝ))
  simp only [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  rw [two_mul]
  exact h

/-- Sum the endpoint budgets with the normalized squared amplitudes. -/
theorem budget (hn : ∑ i, ψ i^2 = 1) :
    (∑ i, ∑ j, (ψ i^2+ψ j^2)*(length i j:ℝ)) ≤ (n:ℝ)*(n-1) := by
  have he : (∑ i, ∑ j, ψ j^2*(length i j:ℝ)) = ∑ i, ∑ j, ψ i^2*(length i j:ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [length,length,add_comm]
  simp only [add_mul,Finset.sum_add_distrib,he]
  rw [← two_mul,Finset.mul_sum]
  simp only [Finset.mul_sum]
  have ht (i : Fin n) :
      (∑ j, 2*(ψ i^2*(length i j:ℝ))) ≤ ψ i^2*((n:ℝ)*(n-1)) := by
    rw [← Finset.mul_sum,← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (triangular i) (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum fun i _ => ht i) ?_
  rw [← Finset.sum_mul,hn,one_mul]

end Segment

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
