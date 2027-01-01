/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rotation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Stationary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact normalized stationary orbit separating the two height readings
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


namespace Rotation

/-- A vector in the nullspace of A+B. -/
def seed : Space (Fin 3) := WithLp.toLp 2 ![(1:ℂ),-1,0]

/-- The exact state normalized in the physical Euclidean norm. -/
def input : Space (Fin 3) := ‖seed‖⁻¹ • seed

/-- The normalization constant is √2. -/
theorem seed_sq : ‖seed‖^2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  norm_num [seed,Fin.sum_univ_succ]

/-- The inverse normalization is strictly below one. -/
theorem seed_gt : 1 < ‖seed‖ := by
  nlinarith [norm_nonneg seed,seed_sq]

/-- The state satisfies the quantum normalization convention. -/
theorem normalized : ‖input‖ = 1 := by
  have h : 0 < ‖seed‖ := by linarith [seed_gt]
  rw [input,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']

/-- The two active generators cancel exactly on the initial vector. -/
theorem vanishes : onState seed active.sum = 0 := by
  ext i
  fin_cases i <;> norm_num [onState_eq,seed,active,A,B,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ]

/-- Time evolution leaves the normalized input fixed. -/
theorem orbit_fixed (s : ℝ) : orbit active.sum input s = input := by
  apply stationary
  rw [input,onState_smul,vanishes,smul_zero]

/-- Both active actions have norm one before normalization. -/
theorem active_seed (X : Matrix (Fin 3) (Fin 3) ℂ) (hx : X ∈ active) :
    ‖onState seed X‖ = 1 := by
  have he : ‖onState seed X‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [active,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;>
      norm_num [seed,onState_eq,A,B,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  nlinarith [norm_nonneg (onState seed X)]

/-- The closing direction acts with norm √2 before normalization. -/
theorem closing_seed : ‖onState seed C‖ = ‖seed‖ := by
  have he : ‖onState seed C‖^2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [seed,onState_eq,C,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  nlinarith [seed_sq,seed_gt,norm_nonneg (onState seed C)]

/-- At every physical time the two input summands have action norm
1/√2 on the exact orbit. -/
theorem active_action (s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℂ) (hx : X ∈ active) :
    ‖onState (orbit active.sum input s) X‖ = ‖seed‖⁻¹ := by
  rw [orbit_fixed,input,onState_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    active_seed X hx,mul_one]

/-- The third basis rotation has unit action norm. -/
theorem closing_action : ‖onState input C‖ = 1 := by
  have h : 0 < ‖seed‖ := by linarith [seed_gt]
  rw [input,onState_smul,norm_smul,Real.norm_of_nonneg (by positivity),closing_seed,
    inv_mul_cancel₀ h.ne']

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
