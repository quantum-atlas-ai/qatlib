/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound on the size of the leading remainder for all pure qubit inputs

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
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Foundations.PureStateMath.BornBridge

namespace ResetExample

/-- Evaluate the squared Euclidean norm using a scalar column Gram. -/
theorem test {A : Matrix (Fin 2 × Fin 3) (Fin 2) ℂ} {a : ℝ}
    (h : Aᴴ*A = (a:ℂ) • (1 : Operator 2)) {x : QState (Fin 2)} (hx : Normalized x) :
    ‖toEuclidean_fromVec (A *ᵥ x)‖^2 = a := by
  have hm : Inner (A *ᵥ x) (A *ᵥ x) = a := by
    rw [inner_mulVec_left_rect,Matrix.mulVec_mulVec,h,Matrix.smul_mulVec,Matrix.one_mulVec]
    have hi := (normalized_iff_inner_self x).mp hx
    calc
      _ = (a:ℂ) * Inner x x := by
        rw [inner_apply,inner_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [hi,mul_one]
  rw [norm_toEuclidean_sq_eq_re_inner,hm,Complex.ofReal_re]

/-- The initialized vector is normalized on the joint space. -/
theorem initialized {x : QState (Fin 2)} (hx : Normalized x) :
    ‖toEuclidean_fromVec (seed *ᵥ x)‖ = 1 := by
  have h : seedᴴ*seed = ((1:ℝ) : ℂ) • (1 : Operator 2) := by
    rw [Complex.ofReal_one,one_smul]
    exact insert_isometry _ _
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [test h hx,one_pow]

/-- Equation (116) permits the actual first-order norm. The omitted
second-order coefficient comes from a vector of squared norm 32/27. -/
theorem exact_weights {x : QState (Fin 2)} (hx : Normalized x) :
    ‖toEuclidean_fromVec (off *ᵥ (seed *ᵥ x))‖^2 = 8/9 ∧
    ‖toEuclidean_fromVec (off^2 *ᵥ (seed *ᵥ x))‖^2 = 32/27 := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact ⟨test (by push_cast; exact weights.1) hx,test (by push_cast; exact weights.2) hx⟩

/-- A rational lower bound leaves room for a uniform cubic tail. -/
theorem lower {x : QState (Fin 2)} (hx : Normalized x) :
    27/25 < ‖toEuclidean_fromVec (off^2 *ᵥ (seed *ᵥ x))‖ := by
  apply (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [(exact_weights hx).2]
  norm_num

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
