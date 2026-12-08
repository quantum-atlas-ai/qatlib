/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.BooleanAnalysis.BoundedPolyInfluence
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.BooleanAnalysis.BoundedPolyInfluence

namespace QatlibTests.BoundedPolyInfluenceRegression

private noncomputable def mixed : SignCube (Fin 2) → ℝ :=
  evaluate fun s => if s = Finset.univ then 3 / 4 else if s = {0} then 1 / 4 else 0

example : coefficient (truncate 1 mixed) {0} = 1 / 4 := by
  norm_num [mixed, show ({0} : Finset (Fin 2)) ≠ Finset.univ by decide]

private theorem mixed_residual_energy : meanSquare (residual 1 mixed) = 9 / 16 := by
  have h (s : Finset (Fin 2)) :
      coefficient (residual 1 mixed) s = if s = Finset.univ then 3 / 4 else 0 := by
    rw [coefficient_residual, mixed, coefficient_evaluate]
    by_cases hfull : s = Finset.univ
    · subst s
      norm_num
    · by_cases hsingle : s = {0}
      · subst s
        simp [hfull]
      · simp [hfull, hsingle]
  rw [mean_square_eq_energy, weightedEnergy]
  simp_rw [h, one_mul, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  norm_num

example : uniformVariance mixed - uniformVariance (truncate 1 mixed) = 9 / 16 := by
  rw [variance_truncate_loss, mixed_residual_energy]

example : totalInfluence mixed - totalInfluence (truncate 1 mixed) ≤ 9 / 8 := by
  have h := total_influence_truncate_loss_le 1 mixed
  rw [mixed_residual_energy] at h
  norm_num at h ⊢
  exact h

end QatlibTests.BoundedPolyInfluenceRegression
