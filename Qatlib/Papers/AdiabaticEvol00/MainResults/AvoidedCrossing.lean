/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# The gap of the perturbed one-qubit crossing

[FarhiEtAl2000], §3.1, Eq. (3.4), interpolates between a perturbed diagonal driver and
a one-bit problem Hamiltonian. Its two eigenvalues are the roots of a quadratic.
Completing the square in the interpolation parameter locates the minimum gap on
the entire path and quantifies the small-perturbation approximation.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.AdiabaticEvol00.MainResults

/-- The real symmetric one-qubit Hamiltonian in the computational basis. -/
def crossingMatrix (ε s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s, ε * (1 - s); ε * (1 - s), 1 - s]

/-- The nonnegative difference between the two eigenvalues of the interpolating matrix. -/
def crossingGap (ε s : ℝ) : ℝ := Real.sqrt ((2 * s - 1) ^ 2 + 4 * (ε * (1 - s)) ^ 2)

/-- The two spectral values of the perturbed interpolation are centered at one half
and differ by the square root of the characteristic discriminant. -/
theorem mem_crossing_spectrum_iff (ε s x : ℝ) :
    x ∈ spectrum ℝ (crossingMatrix ε s) ↔
      x = (1 - crossingGap ε s) / 2 ∨ x = (1 + crossingGap ε s) / 2 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  have hs : crossingGap ε s ^ 2 = (2 * s - 1) ^ 2 + 4 * (ε * (1 - s)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [Matrix.det_fin_two, crossingMatrix, Matrix.scalar_apply, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]
  constructor
  · intro h
    have hz : (x - (1 - crossingGap ε s) / 2) * (x - (1 + crossingGap ε s) / 2) = 0 := by
      nlinarith [hs]
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · rintro (rfl | rfl) <;> nlinarith [hs]

/-- For nonnegative coupling the set of gaps along the closed interpolation interval
has least element `ε / √(1 + ε²)`. -/
theorem isLeast_crossing_gap {ε : ℝ} (hε : 0 ≤ ε) :
    IsLeast (crossingGap ε '' Set.Icc 0 1) (ε / Real.sqrt (1 + ε ^ 2)) := by
  let v := (1 + 2 * ε ^ 2) / (2 * (1 + ε ^ 2))
  have hd : 0 < 1 + ε ^ 2 := by positivity
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [v]; positivity
    · dsimp [v]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hform (s : ℝ) : (2 * s - 1) ^ 2 + 4 * (ε * (1 - s)) ^ 2 =
      ε ^ 2 / (1 + ε ^ 2) + 4 * (1 + ε ^ 2) * (s - v) ^ 2 := by
    dsimp [v]
    field_simp [hd.ne']
    ring
  have hmin : crossingGap ε v = ε / Real.sqrt (1 + ε ^ 2) := by
    simp [crossingGap, hform, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε]
  refine ⟨⟨v, hv, hmin⟩, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  rw [← hmin]
  unfold crossingGap
  apply Real.sqrt_le_sqrt
  rw [hform v, hform s]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (by positivity)

/-- Every positive coupling admits a path point with a gap strictly below the coupling. -/
theorem exists_crossing_gap_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, crossingGap ε s < ε := by
  obtain ⟨s, hs, hgap⟩ := (isLeast_crossing_gap hε.le).1
  refine ⟨s, hs, hgap ▸ ?_⟩
  apply div_lt_self hε
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hε])

/-- The ratio of the exact minimum to the coupling tends to one from the positive side. -/
theorem crossing_min_ratio_tendsto :
    Filter.Tendsto (fun ε : ℝ => (ε / Real.sqrt (1 + ε ^ 2)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h : ContinuousAt (fun ε : ℝ => 1 / Real.sqrt (1 + ε ^ 2)) 0 := by fun_prop (disch := norm_num)
  have ht : Filter.Tendsto (fun ε : ℝ => 1 / Real.sqrt (1 + ε ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Set.Ioi 0)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : ε ≠ 0 := ne_of_gt hε
  field_simp

end Qatlib.Papers.AdiabaticEvol00.MainResults
