/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The left rate, right rate and gain for every original jump

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}


namespace Padding

private theorem double_sqrt (hu : 0 ≤ u) :
    (Real.sqrt u : ℂ) * Real.sqrt u = (u : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hu

private theorem rate (A : Operator D) (hu : 0 ≤ u) :
    (pad ((Real.sqrt u : ℂ) • A))ᴴ * pad ((Real.sqrt u : ℂ) • A) =
      pad ((u : ℂ) • (Aᴴ*A)) := by
  rw [pad_adjoint,product,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.star_def,Complex.conj_ofReal,double_sqrt hu]

/-- The padded gain has no output in the opposite sector. -/
theorem gain_scaled (S : Spec D m) (hu : 0 ≤ u) (X : Operator D) :
    gain (raised S u).jump (sector 0 X) = sector 0 ((u : ℂ) • gain S.jump X) := by
  rw [gain_apply,gain_apply,Finset.smul_sum,← sector_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [raised,pad_adjoint,left,right,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,double_sqrt hu]

/-- The loss term on the left has the same time factor as the gain. -/
theorem loss_left (S : Spec D m) (hu : 0 ≤ u) (X : Operator D) :
    Euler.gram (raised S u).jump * sector 0 X =
      sector 0 ((u : ℂ) • (Euler.gram S.jump * X)) := by
  simp only [Euler.gram,Matrix.sum_mul,raised,rate _ hu,left,Matrix.smul_mul,
    sector_sum,Finset.smul_sum]

/-- Right loss term, including non-Hermitian jumps. -/
theorem loss_right (S : Spec D m) (hu : 0 ≤ u) (X : Operator D) :
    sector 0 X * Euler.gram (raised S u).jump =
      sector 0 ((u : ℂ) • (X * Euler.gram S.jump)) := by
  simp only [Euler.gram,Matrix.mul_sum,raised,rate _ hu,right,Matrix.mul_smul,
    sector_sum,Finset.smul_sum]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
