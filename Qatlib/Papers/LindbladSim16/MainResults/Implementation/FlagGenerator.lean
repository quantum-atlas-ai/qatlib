/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagJump
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact action of the enlarged generator on all input matrices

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

/-- The physical generator is multiplied by u on the active corner. -/
theorem generator (S : Spec D m) (hu : 0 ≤ u) (X : Operator D) :
    (raised S u).generator (sector 0 X) = sector 0 ((u : ℂ) • S.generator X) := by
  have hL : (raised S u).ham * sector 0 X = sector 0 ((u : ℂ) • (S.ham * X)) := by
    change pad _ * sector 0 X = _
    rw [left,Matrix.smul_mul]
  have hR : sector 0 X * (raised S u).ham = sector 0 ((u : ℂ) • (X * S.ham)) := by
    change sector 0 X * pad _ = _
    rw [right,Matrix.mul_smul]
  simp only [Spec.generator_apply,Spec.drift_adjoint]
  simp only [Spec.drift,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,hL,hR,loss_left S hu,loss_right S hu,
    gain_scaled S hu,sector_smul,sector_sub,sector_add]
  congr 1
  module

/-- Every coefficient of the exponential series stays on the same corner. -/
theorem iterate (S : Spec D m) (hu : 0 ≤ u) (X : Operator D) (k : ℕ) :
    ((raised S u).generator^[k]) (sector 0 X) =
      sector 0 (((u : ℂ)^k) • (S.generator^[k]) X) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_smul]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,generator S hu,map_smul,smul_smul,pow_succ',
      Function.iterate_succ_apply']

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
