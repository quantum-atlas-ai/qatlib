/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Perturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual normalization and degeneracy of the case-two block

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {γ : ℝ}

/-- The real normalized direction in the w,e₃ plane. -/
def axis (k l m : ℕ) : Fin 3 → ℝ :=
  ![coefficient k l m*(separation k l m / Real.sqrt k),0,coefficient k l m]

/-- The r direction in the same coordinates. -/
def restAxis : Fin 3 → ℝ := ![0,1,0]

/-- The real column agrees with the existing complex coupling vector. -/
theorem source_axis (k l m : ℕ) :
    (fun i => (axis k l m i:ℂ)) =
      (coefficient k l m:ℂ) • PerturbBounds.couplingVec (separation k l m) k := by
  funext i
  fin_cases i <;> simp [axis,PerturbBounds.couplingVec]

/-- Its third component is strictly positive for nonempty neighbor cells. -/
theorem coefficient_pos (hk : 0 < k) (l m : ℕ) : 0 < coefficient k l m :=
  PerturbBounds.couplingNormalization_pos _ (by positivity)

/-- The displayed vector c is normalized and perpendicular to r. -/
theorem orthonormal (hk : 0 < k) (l m : ℕ) :
    restAxis ⬝ᵥ axis k l m = 0 ∧ restAxis ⬝ᵥ restAxis = 1 ∧
      axis k l m ⬝ᵥ axis k l m = 1 := by
  have hp : 0 < 1+(separation k l m)^2/k := by positivity
  have hc : (coefficient k l m)^2 * (1+(separation k l m)^2/k) = 1 := by
    rw [coefficient,div_pow,Real.sq_sqrt hp.le,one_pow,one_div,inv_mul_cancel₀ hp.ne']
  have hs : (separation k l m / Real.sqrt k)^2 = (separation k l m)^2/k := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
  simp [dotProduct,Fin.sum_univ_three,restAxis,axis]
  rw [← hs] at hc
  linarith only [hc]

/-- The r column is the unperturbed eigenvector for every rate. -/
theorem rest_eigen (k l m γ : ℝ) :
    sparseLead k l m γ *ᵥ restAxis = (-γ*k) • restAxis := by
  funext i
  fin_cases i <;> simp [sparseLead,restAxis,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

/-- The critical degeneracy relation is exact under (2). -/
theorem resonance (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    (gammaC2 k n m*k - 1) * separation k l m = gammaC2 k n m*k := by
  have hn : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hd : 0 < ((n:ℝ)-1)*m := by positivity
  rw [separation_eq h hk hb hm,gammaC2,total]
  field_simp
  ring

/-- The second column of the degenerate plane is an exact eigenvector
of the leading block, without dropping the one in (8). -/
theorem mode_eigen (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    sparseLead k l m (gammaC2 k n m) *ᵥ axis k l m =
      (-(gammaC2 k n m)*k) • axis k l m := by
  have he := resonance h hk hb hm
  have hx : Real.sqrt k ≠ 0 := by positivity
  funext i
  fin_cases i <;> simp [sparseLead,axis,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  · field_simp
    rw [Real.sq_sqrt (by positivity)]
    linear_combination coefficient k l m * he
  · field_simp
    unfold separation
    ring

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
