/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HoldFlow
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The non-strict sign allows a periodic two-site walk

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical


open Qatlib.Concepts.GraphLaplacian.LaplacianPsd

namespace Periodic

/-- The path with one edge. -/
abbrev pair := SimpleGraph.pathGraph 2

/-- Take W equal to minus the maximum degree. -/
def potential : Fin 2 → ℝ := fun _ => -1

/-- Both off-diagonal transitions have probability one. -/
def alternating := walkMatrix pair potential 1 (-1)

/-- The diagonal sign hypothesis of Proposition 3 holds with equality. -/
theorem cutoff (i : Fin 2) : potential i = -(pair.maxDegree:ℝ) := by
  have h : pair.maxDegree = 1 := by decide
  rw [h,potential,Nat.cast_one]

/-- The all-ones vector is a positive ground direction. -/
theorem positive : IsEigenstate pair potential 1 (-1) ∧ level pair potential = -1 := by
  refine ⟨?_,unshifted _ (-1)⟩
  funext i
  rw [hamiltonian_mulVec,degree_eq_mathlib]
  simp [potential]

/-- The period-two kernel in the computational basis. -/
theorem matrix : alternating = !![0,1;1,0] := by
  have hd (i : Fin 2) : pair.degree i = 1 := by fin_cases i <;> decide
  ext i j
  rw [alternating,walkMatrix,hamiltonian_apply,hd]
  fin_cases i <;> fin_cases j <;>
    norm_num [potential,pair,SimpleGraph.pathGraph_adj]

/-- Every even power is the identity. -/
theorem even (n : ℕ) : alternating^(n+n) = 1 := by
  have he : alternating^2 = 1 := by
    rw [sq,matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  rw [← two_mul,pow_mul,he,one_pow]

/-- The powers have no common row limit, despite the sign hypothesis of Proposition 3. -/
theorem no_limit : ¬∃ π, Chain.Common alternating π := by
  rintro ⟨π,h⟩
  have ht : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ n+n by omega) tendsto_id
  have hh (i : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 = π 0 := by
    have h' : Tendsto (fun _ : ℕ => (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0) atTop
        (nhds (π 0)) := by simpa only [Function.comp_def,even] using (h i 0).comp ht
    exact tendsto_nhds_unique tendsto_const_nhds h'
  have hf := (hh 0).trans (hh 1).symm
  norm_num at hf

end Periodic

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
