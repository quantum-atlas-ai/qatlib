/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeSecond
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Variational
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full real spike quadratic form

The spin matrix contributes precisely n undirected bonds. The energy
retains both the common driver shift and the single raised layer.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Matrix Coherent Finset

variable {n : ℕ}

private theorem transpose_mean (x : Fin (n+1) → ℝ) :
    mean x (upper n)ᵀ = mean x (upper n) := by
  change x ⬝ᵥ ((upper n)ᵀ *ᵥ x) = x ⬝ᵥ (upper n *ᵥ x)
  rw [mulVec_transpose,dotProduct_comm,dotProduct_mulVec]

/-- All nearest-neighbor terms in the physical Hamming-weight basis. -/
theorem transverse (x : Fin (n+1) → ℝ) :
    mean x (spinSx n) = ∑ i : Fin n, edge n i * x i.castSucc * x i.succ := by
  rw [spin_split,mean_add,transpose_mean,← two_mul,mean,Fin.sum_univ_castSucc]
  have hz : (upper n *ᵥ x) (Fin.last n) = 0 := by simp [upper_apply]
  rw [hz,mul_zero,add_zero,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : (upper n *ᵥ x) i.castSucc = 1/2 * edge n i * x i.succ := by
    rw [upper_apply,dite_eq_left (show i.castSucc.val < n from i.isLt)]
    rfl
  rw [he]
  ring

/-- The unshifted unit driver in quadratic-form coordinates. -/
theorem driver (x : Fin (n+1) → ℝ) :
    mean x (unitDriver n) = (n:ℝ)/2 * mass x - mean x (spinSx n) := by
  rw [unitDriver,mean,sub_mulVec,smul_mulVec,one_mulVec]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
  congr 1
  rw [mass,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Shifted physical energy in tridiagonal form, with both endpoints. -/
theorem energy (x : Fin (n+1) → ℝ) (s E : ℝ) :
    excess (spikeField n 1 s) E x =
      (∑ i, ((1-s)*((n:ℝ)/2) + s*spikeCost n i.val - E) * (x i)^2) -
        (1-s) * ∑ i : Fin n, edge n i * x i.castSucc * x i.succ := by
  rw [excess,spikeField,one_smul,mean_add,mean_smul,mean_smul,driver,transverse,
    spikeHP,mean_diag]
  rw [mul_sub]
  have hs (i : Fin (n+1)) : s * spikeCost n i * (x i)^2 = s * (x i^2 * spikeCost n i) := by ring
  simp only [mass,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,hs,← mul_sum]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
