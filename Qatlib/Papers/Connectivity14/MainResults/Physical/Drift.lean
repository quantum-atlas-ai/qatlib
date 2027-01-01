/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evolution from a small Hamiltonian residual

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- Evaluation of a matrix on a fixed input is a bounded linear map. -/
def sample (v : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => op B v
    map_add' := by intro A B; rw [map_add]; rfl
    map_smul' := by intro c B; rw [map_smul]; rfl }

/-- Matrix velocity with the generator on the input side. -/
theorem motion (H : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (HamiltonianEvolution H)
      ((-Complex.I) • (HamiltonianEvolution H t * H)) t := by
  have he : HamiltonianEvolution H =
      fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H)) := by
    funext s
    unfold HamiltonianEvolution
    congr 1
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul]
    ring
  rw [he]
  simpa only [Matrix.mul_smul] using!
    hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • H) t

/-- Strong velocity on a specified state. -/
theorem state_velocity (H : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (t : ℝ) :
    HasDerivAt (fun s => walk H s v) ((-Complex.I) • walk H t (op H v)) t := by
  have hd := ((sample v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (motion H t)
  change HasDerivAt (fun s => walk H s v)
    (op ((-Complex.I) • (HamiltonianEvolution H t * H)) v) t at hd
  rw [map_smul,map_mul] at hd
  exact hd

/-- The norm error accumulates with the generator applied to the
initial state, without a full operator norm estimate. -/
theorem drift (hh : H.IsHermitian) (v : EuclideanSpace ℂ ι) (ht : 0 ≤ t) :
    ‖walk H t v - v‖ ≤ t * ‖op H v‖ := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := ‖op H v‖)
    (fun s _ => (state_velocity H v s).hasDerivWithinAt) (by
      intro s _
      rw [norm_smul,norm_neg,Complex.norm_I,one_mul,walk_norm hh]) t ⟨ht,le_rfl⟩
  have hz : walk H 0 v = v := by rw [walk,hamiltonianEvolution_zero,map_one]; rfl
  rwa [hz,sub_zero,mul_comm] at he

end Qatlib.Papers.Connectivity14.MainResults.Physical
