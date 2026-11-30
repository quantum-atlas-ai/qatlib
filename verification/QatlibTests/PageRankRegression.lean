/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.AdiabPageRank12.ReversibleWalk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-page Google matrix regression

With the identity transition and nonuniform teleportation, the stationary
distribution is the teleportation distribution. Its adiabatic readout
squares the entries. The reversible walk admits a different encoding and
uses the same positive stationary distribution.
-/

namespace QatlibTests.PageRankRegression

open Matrix
open Qatlib.Papers.AdiabPageRank12
open scoped Matrix

private noncomputable def q : Fin 2 → ℝ := ![3 / 4, 1 / 4]

private noncomputable def G : Matrix (Fin 2) (Fin 2) ℝ := googleMatrix 1 q (1 / 2)

private theorem q_mass : mass q = 1 := by norm_num [mass, q, Fin.sum_univ_two]

private theorem q_positive (i : Fin 2) : 0 < q i := by fin_cases i <;> norm_num [q]

private theorem q_fixed : G *ᵥ q = q := by
  rw [G, google_mulvec, q_mass, one_smul, one_mulVec]
  funext i
  change 1 / 2 * q i + (1 - 1 / 2) * q i = q i
  ring

private theorem reversible : Reversible G q := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [G, q, googleMatrix, teleport, Matrix.one_apply]

/-- The two-page Gram Hamiltonian has PageRank at eigenvalue zero. -/
example : hamiltonian G *ᵥ q = 0 := (hamiltonian_mulvec_eq_zero_iff G q).mpr q_fixed

/-- The first Born probability is the normalized square of three quarters. -/
example : Complex.normSq (pageRankKet q 0) = 9 / 10 := by
  rw [page_rank_born]
  norm_num [dotProduct, q, Fin.sum_univ_two]

/-- Damping by one half certifies a Gram gap of one eighth for two pages. -/
example : ResidualGap G q (1 / 8) := by
  convert google_residual_gap (one_mem (colStochastic ℝ (Fin 2))) q
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) q_fixed q_mass using 1 <;> norm_num [G]

/-- The reversible walk annihilates the square-root encoding. -/
example : walkHamiltonian G *ᵥ (fun i => Real.sqrt (q i)) = 0 := by
  have hG : G ∈ colStochastic ℝ (Fin 2) :=
    google_mem_col_stochastic (one_mem _) (fun i => (q_positive i).le) q_mass (by norm_num) (by norm_num)
  exact walk_ground (fun _ _ => nonneg_of_mem_colStochastic hG) q_positive reversible q_fixed

end QatlibTests.PageRankRegression
