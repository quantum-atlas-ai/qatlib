/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.CubeRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted maximum principle on the whole hypercube
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}

/-- A nonzero vector admits a positive maximum ratio to any positive reference. -/
theorem maximum (hx : ∀ z, 0 < x z) (hy : y ≠ 0) :
    ∃ z, 0 < |y z| ∧ ∀ w, |y w| *x z ≤ |y z| *x w := by
  obtain ⟨z,_,hh⟩ := Finset.exists_max_image Finset.univ (fun z => |y z|/x z) Finset.univ_nonempty
  have hm (w) := (div_le_div_iff₀ (hx w) (hx z)).mp (hh w (mem_univ _))
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hy
  have ht : y u ≠ 0 := hu
  have hv := (mul_pos (abs_pos.mpr ht) (hx z)).trans_le (hm u)
  exact ⟨z,pos_of_mul_pos_left hv (hx u).le,hm⟩

/-- Taking absolute values gives a row inequality irrespective of the sign
of the diagonal excess or of the trial eigenvector. -/
theorem CubeRow.absolute (h : CubeRow q n s μ y) (hf : 0 ≤ field n s) (z : Bits n) :
    (Tunneling.onsite q n (hammingWeight z) s-μ)*|y z| ≤
      field n s/2 * ∑ i, |y (Annealing.flip i z)| := by
  have he := congrArg abs (h z)
  have hp := div_nonneg hf (by norm_num : (0:ℝ) ≤ 2)
  rw [abs_mul,abs_mul,abs_of_nonneg hp] at he
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
    (he.trans_le (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp))

/-- The total slack at a maximizing ratio is limited by the spectral increment. -/
theorem total_slack (he : CubeRow q n s E₀ x) (hx : ∀ z, 0 < x z)
    (hy : CubeRow q n s μ y) (hf : 0 ≤ field n s) (z : Bits n) :
    field n s/2*(∑ i, (|y z| *x (Annealing.flip i z)-|y (Annealing.flip i z)| *x z)) ≤
      (μ-E₀)*|y z| *x z := by
  rw [sum_sub_distrib,← mul_sum,← sum_mul]
  linarith only [congrArg (fun v => |y z| *v) (he z),
    mul_le_mul_of_nonneg_right (hy.absolute hf z) (hx z).le]

/-- A strictly positive physical eigenvector realizes the lowest energy. -/
theorem bottom_eigen (he : CubeRow q n s E₀ x) (hx : ∀ z, 0 < x z)
    (hy : CubeRow q n s μ y) (hf : 0 ≤ field n s) (hy' : y ≠ 0) : E₀ ≤ μ := by
  obtain ⟨z,hz,hm⟩ := maximum hx hy'
  have hh := total_slack he hx hy hf z
  have ht := (mul_nonneg (div_nonneg hf (by norm_num : (0:ℝ) ≤ 2))
    (sum_nonneg fun i _ => sub_nonneg.mpr (hm (Annealing.flip i z)))).trans hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left ht (hx z)) hz)

/-- If the maximizing site of another eigenvector has a zero neighbor,
the corresponding edge already costs positive energy. -/
theorem zero_neighbor (he : CubeRow q n s E₀ x) (hx : ∀ z, 0 < x z)
    (hy : CubeRow q n s μ y) (hf : 0 ≤ field n s)
    (hz : 0 < |y z|) (hm : ∀ w, |y w| *x z ≤ |y z| *x w)
    {i : Fin n} (hi : y (Annealing.flip i z) = 0) :
    field n s/2*x (Annealing.flip i z) ≤ (μ-E₀)*x z := by
  have ht := single_le_sum (f := fun j => |y z| *x (Annealing.flip j z)-|y (Annealing.flip j z)| *x z)
    (fun j _ => sub_nonneg.mpr (hm (Annealing.flip j z))) (mem_univ i)
  rw [hi,abs_zero,zero_mul,sub_zero] at ht
  apply le_of_mul_le_mul_right _ hz
  linarith only [(mul_le_mul_of_nonneg_left ht (div_nonneg hf (by norm_num : (0:ℝ) ≤ 2))).trans (total_slack he hx hy hf z)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
