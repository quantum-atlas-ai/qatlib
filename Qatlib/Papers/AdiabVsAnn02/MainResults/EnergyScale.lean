/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.DriverScale
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing ordered spectral gaps under changes of energy scale

In the paths of arXiv:quant-ph/0201031v1 one must distinguish the
gap of a particular matrix from its minimum over time. Here the lowest
two eigenvalues are sorted with their multiplicities, so degeneracies
and scalar shifts are included.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults

open Matrix Unitary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

private theorem roots_affine (hA : A.IsHermitian) (t c : ℝ) :
    (t • A + c • (1:Matrix ι ι ℝ)).charpoly.roots =
      A.charpoly.roots.map (fun u => t*u+c) := by
  have hd : diagonal (fun j => t * hA.eigenvalues j + c) =
      t • diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hA.eigenvalues) + c • (1:Matrix ι ι ℝ) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp
    · simp [diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have he : t • A + c • (1:Matrix ι ι ℝ) =
      conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal (fun j => t * hA.eigenvalues j + c)) := by
    rw [hd,map_add,map_smul,map_smul,map_one,← hA.spectral_theorem]
  rw [he,conjStarAlgAut_apply,charpoly_mul_comm,← mul_assoc]
  simp only [Unitary.coe_star_mul_self,one_mul,charpoly_diagonal]
  rw [Polynomial.roots_prod,hA.roots_charpoly_eq_eigenvalues]
  · simp [-map_mul,-map_add]
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

/-- A nonnegative rescaling, a uniform shift and a change preserving
the characteristic polynomial act entrywise on ordered eigenvalues. -/
theorem affine_eigenvalues (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t c : ℝ} (ht : 0 ≤ t)
    (he : B.charpoly = (t • A + c • (1:Matrix ι ι ℝ)).charpoly) :
    hB.eigenvalues₀ = fun i => t * hA.eigenvalues₀ i + c := by
  apply List.ofFn_inj.mp
  rw [← hB.sort_roots_charpoly_eq_eigenvalues₀,he,roots_affine hA,
    hA.roots_charpoly_eq_eigenvalues₀]
  simp only [Fin.univ_val_map,Multiset.map_coe,List.map_ofFn,Function.comp_def,
    RCLike.ofReal_real_eq_id,id_eq,RCLike.re_to_real,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq,← List.sortedGE_iff_pairwise]
  have hm : Antitone (fun i => t*hA.eigenvalues₀ i + c) :=
    fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone h) ht) _
  exact hm.sortedGE_ofFn

/-- Scalar shifts preserve the gap, and a nonnegative scalar rescaling
multiplies the actual eigenvalue gap by the same factor. -/
theorem affine_gap (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t c : ℝ} (ht : 0 ≤ t)
    (he : B.charpoly = (t • A + c • (1:Matrix ι ι ℝ)).charpoly) :
    lowTwoGapD B hB = t * lowTwoGapD A hA := by
  by_cases h : 2 ≤ Fintype.card ι
  · simp [lowTwoGapD,h,lowTwoGap,affine_eigenvalues hA hB ht he]
    ring
  · simp [lowTwoGapD,h]

/-- The instantaneous spectral gap with arbitrary transverse field strength. -/
def spikeFieldGap (n : ℕ) (d s : ℝ) :=
  lowTwoGapD (spikeField n d s) (spikeField_isHermitian n d s)

/-- The earlier spike gap is recovered at its original field. -/
theorem spike_field_legacy (n : ℕ) (s : ℝ) :
    spikeFieldGap n (((n:ℝ)-1)/2) s = spikeGapAt n s := rfl

/-- Positive choices of drive strength give the same path of eigenspaces
up to the explicit change of parameter and energy scale. This formula
compares the actual gaps at corresponding parameter values. -/
theorem spike_gap_scale (n : ℕ) {d s : ℝ} (hd : 0 < d) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let a := (1-s)*d + s
    spikeFieldGap n d s = a * spikeFieldGap n 1 (s/a) := by
  intro a
  obtain ⟨ha,_,he⟩ := spike_reparameterize n hd hs
  exact affine_gap (spikeField_isHermitian n 1 (s/a)) (spikeField_isHermitian n d s)
    (c := 0) ha.le (by rw [he,zero_smul,add_zero])

end Qatlib.Papers.AdiabVsAnn02.MainResults
