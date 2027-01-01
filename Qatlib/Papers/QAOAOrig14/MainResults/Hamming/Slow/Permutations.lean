/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Model

@[expose] public section

/-!
# Permutation symmetry of the interpolating Hamiltonian

The mixer sees a sum over all one-bit flips. Relabeling merely
reorders that sum, and the cost is unchanged because it depends
only on the number of ones.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- Relabel the computational basis using a permutation of the bits. -/
def reindex : Register n →L[ℂ] Register n :=
  op (Matrix.of fun x y => if permute σ x = y then 1 else 0)

/-- The new amplitude at x is the old amplitude at the permuted label. -/
theorem reindex_apply (v : Register n) (x : Fin n → Bool) :
    reindex σ v x = v (permute σ x) := by
  change (Matrix.of (fun z y => if permute σ z = y then (1:ℂ) else 0) *ᵥ v.ofLp) x = _
  simp [Matrix.mulVec,dotProduct]

private theorem flip_perm (i : Fin n) (x : Fin n → Bool) :
    permute σ (toggle i x) = toggle (σ i) (permute σ x) := by
  funext j
  by_cases h : j = σ i
  · subst j
    simp [permute,Equiv.arrowCongr_apply,toggle]
  · have he : σ.symm j ≠ i := fun he => h (σ.symm_apply_eq.mp he)
    simp [permute,Equiv.arrowCongr_apply,toggle,h,he]

private theorem mixer_apply (v : Register n) (x : Fin n → Bool) :
    op (mixer (Fin n)) v x = ∑ i, v (toggle i x) := by
  change (mixer (Fin n) *ᵥ v.ofLp) x = _
  rw [mixer,Matrix.sum_mulVec,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec,dotProduct,bitX]

private theorem mixer_commute (v : Register n) :
    reindex σ (op (mixer (Fin n)) v) = op (mixer (Fin n)) (reindex σ v) := by
  ext x
  rw [reindex_apply,mixer_apply,mixer_apply]
  simp only [reindex_apply,flip_perm]
  exact (Equiv.sum_comp σ (fun i => v (toggle i (permute σ x)))).symm

/-- The initial operator commutes with every bit permutation. -/
theorem start_commute (v : Register n) :
    reindex σ (start n v) = start n (reindex σ v) := by
  simp only [start,_root_.smul_apply,_root_.sub_apply,
    one_apply_eq_self,map_smul,map_sub,mixer_commute]

/-- The terminal objective is diagonal with the exact finite costs. -/
theorem finish_apply (v : Register n) (x : Fin n → Bool) :
    finish n v x = (cost x:ℂ) * v x := by
  change (driver cost *ᵥ v.ofLp) x = _
  rw [driver,Matrix.mulVec_diagonal]

/-- The final operator commutes with every bit permutation. -/
theorem finish_commute (v : Register n) :
    reindex σ (finish n v) = finish n (reindex σ v) := by
  ext x
  rw [reindex_apply,finish_apply,finish_apply,reindex_apply,cost,cost,weight_permute]

/-- The full interpolating Hamiltonian has the same symmetry. -/
theorem path_commute (s : ℝ) (v : Register n) :
    reindex σ (path n s v) = path n s (reindex σ v) := by
  simp only [path,line,_root_.add_apply,_root_.smul_apply,
    map_add,ContinuousLinearMap.map_smul_of_tower,start_commute,finish_commute]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
