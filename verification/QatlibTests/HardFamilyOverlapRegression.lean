/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GradNoSpeedup20.MainResults.OrthonormalObjective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict consumer for the orthonormal hard objective

The two coordinate directions have a positive penalty scale given by the
source parameter relation. The consumer obtains a minimizer and tests its
overlap guarantee in both directions.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace

namespace QatlibTests.HardFamilyOverlapRegression

open Qatlib.Papers.GradNoSpeedup20

/-- The two standard orthonormal directions. -/
private noncomputable def directions : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 2)

example :
    let ε : ℝ := 1 / (10 * Real.sqrt 2)
    ∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 ∧ hardObjective directions (ε / 2) x ≤ -9 * ε ∧
      ∀ i : Fin 2, ⟪directions i, x⟫_ℝ ≤ -8 * ε := by
  intro ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hγ : 0 ≤ ε / 2 := by positivity
  have hs : 10 * ε * Real.sqrt (((1 : ℕ) : ℝ) + 1) = 1 := by
    dsimp [ε]
    norm_num
    field_simp
  have hp : (((1 : ℕ) : ℝ) + 1) * (ε / 2) ≤ ε := by
    norm_num
    linarith
  have hv : Orthonormal ℝ directions :=
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 2)).orthonormal
  obtain ⟨x, hx, _, hf, hOverlap⟩ :=
    exists_minimum_and_approximate_overlap directions hv hε.le hγ hs hp
  refine ⟨x, hx, hf, hOverlap x ?_⟩
  simpa only [sub_self, abs_zero] using hε.le

end QatlibTests.HardFamilyOverlapRegression
