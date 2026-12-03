/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sharp quadrature cutoff

The specific hard-cutoff example appears in [OudotEtAl2015], journal note 42,
and in note 36 of the [fixed preprint](https://arxiv.org/pdf/1410.8421v3).

The boxes lie in the actual two-dimensional quadrature coordinate space. The
pointwise cutoff is constant on each product of two boxes. The resulting finite
matrix has a negative quadratic form.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.TwoModeCat14.MainResults

open scoped Matrix

/-- First-coordinate center of box `i` at cutoff width `ε`. -/
noncomputable def boxCenter (ε : ℝ) (i : Fin 3) : ℝ :=
  3 * (i.val : ℝ) * ε / 4

/-- Open box of half-width `ε/16`, with common second-coordinate center zero. -/
def InCutoffBox (ε : ℝ) (i : Fin 3) (x : ℝ × ℝ) : Prop :=
  |x.1 - boxCenter ε i| < ε / 16 ∧ |x.2| < ε / 16

/-- The note's sharp cutoff, which requires both quadrature differences below `ε`. -/
noncomputable def hardMask (ε : ℝ) (x y : ℝ × ℝ) : ℝ :=
  if |x.1 - y.1| < ε ∧ |x.2 - y.2| < ε then 1 else 0

/-- Matrix of the actual hard-mask values on the nine box products. -/
def boxMaskMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1

/-- For every positive cutoff width the mask is constant on each box product. -/
theorem hard_mask_eq_box_matrix {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) {x y : ℝ × ℝ}
    (hx : InCutoffBox ε i x) (hy : InCutoffBox ε j y) :
    hardMask ε x y = boxMaskMatrix i j := by
  have hxi := abs_lt.mp hx.1
  have hxj := abs_lt.mp hy.1
  have hyi := abs_lt.mp hx.2
  have hyj := abs_lt.mp hy.2
  have hSecond : |x.2 - y.2| < ε := abs_lt.mpr
    ⟨by linarith [hyi.1, hyj.2], by linarith [hyi.2, hyj.1]⟩
  by_cases hFar : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
  · have hFirst : ¬ |x.1 - y.1| < ε := by
      intro hClose
      have hBound := abs_lt.mp hClose
      rcases hFar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num [boxCenter] at hxi hxj
        linarith [hxi.2, hxj.1, hBound.1]
      · norm_num [boxCenter] at hxi hxj
        linarith [hxi.1, hxj.2, hBound.2]
    simp [hardMask, boxMaskMatrix, hFar, hFirst]
  · have hCenter :
        -(3 * ε / 4) ≤ boxCenter ε i - boxCenter ε j ∧
          boxCenter ε i - boxCenter ε j ≤ 3 * ε / 4 := by
      constructor <;> (fin_cases i <;> fin_cases j <;> simp at hFar)
      all_goals norm_num [boxCenter]
      all_goals linarith
    have hFirst : |x.1 - y.1| < ε := abs_lt.mpr
      ⟨by linarith [hxi.1, hxj.2, hCenter.1], by linarith [hxi.2, hxj.1, hCenter.2]⟩
    simp [hardMask, boxMaskMatrix, hFar, hFirst, hSecond]

/-- The real vector with coefficients `(1,-1,1)` on the three boxes. -/
def maskWitness : Fin 3 → ℝ := ![1, -1, 1]

/-- The exact quadratic form of the nine box-product values is negative. -/
theorem mask_quadratic_form : star maskWitness ⬝ᵥ boxMaskMatrix *ᵥ maskWitness = -1 := by
  norm_num [maskWitness, boxMaskMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- The finite box matrix fails positive semidefiniteness. -/
theorem mask_not_posSemidef : ¬ boxMaskMatrix.PosSemidef := by
  intro hPositive
  have h := hPositive.dotProduct_mulVec_nonneg maskWitness
  rw [mask_quadratic_form] at h
  norm_num at h

end Qatlib.Papers.TwoModeCat14.MainResults
