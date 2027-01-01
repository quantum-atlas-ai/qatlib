/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Evolution
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The reduced quadratic approximation is the original Euler map

The coupling is expanded through order two and the system gate through
order one. The common minus-i phase on the excited output amplitudes
cancels under the partial trace. No jump commutation is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

variable (S : Spec D m)

/-- The first two nonconstant Taylor terms of the coupling. -/
def expansion (t : ℝ) : Matrix (Space D m) (Space D m) ℂ :=
  let A := exponent (arrow S) (Real.sqrt t)
  1 + A + (1/2:ℂ) • A^2

/-- The column approximation retaining the bare first-order energy term. -/
def estimate (t : ℝ) : Col D m :=
  expansion S t * seed D m + seed D m * exponent S.ham t

/-- The second-order interaction block is precisely the dissipative drift. -/
theorem square (ht : 0 ≤ t) :
    (exponent (arrow S) (Real.sqrt t))^2 * seed D m =
      (-(t:ℂ)) • (seed D m * gram S.jump) := by
  have hs : (Real.sqrt t : ℂ)^2 = t := by exact_mod_cast Real.sq_sqrt ht
  rw [exponent,smul_pow,neg_sq,mul_pow,Complex.I_sq,hs,neg_one_mul,
    Matrix.smul_mul,second_column]

theorem estimate_eq (ht : 0 ≤ t) :
    estimate S t = seed D m * (1+(t:ℂ) • S.drift) +
      (-(Complex.I*(Real.sqrt t:ℂ))) • jumps S := by
  unfold estimate expansion
  dsimp only
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,square S ht,
    exponent,Matrix.smul_mul,first_column,exponent,Spec.drift]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
  module

theorem initial_slice (ht : 0 ≤ t) :
    slice (estimate S t) none = S.kraus t none := by
  rw [estimate_eq S ht,←seed_read,Matrix.mul_add,←Matrix.mul_assoc,
    show (seed D m)ᴴ * seed D m = 1 from seed_iso D m,
    Matrix.one_mul,Matrix.mul_smul,empty_jump,smul_zero,add_zero]
  rfl

theorem jump_slice (ht : 0 ≤ t) (j : Fin m) :
    slice (estimate S t) (some j) = (-Complex.I) • S.kraus t (some j) := by
  ext x y
  rw [estimate_eq S ht]
  simp [slice,Matrix.mul_apply,seed,jumps,columns,Spec.kraus,mul_assoc]

/-- The stack of selected system amplitudes reduces exactly to the
m+1 Kraus sum on all matrices. -/
theorem reduce_estimate (ht : 0 ≤ t) : discard (estimate S t) = S.step t := by
  apply LinearMap.ext
  intro X
  rw [discard_apply,←columns_slice (estimate S t),columns_reduce,S.step_apply,
    Fintype.sum_option,Fintype.sum_option,initial_slice _ ht]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [jump_slice S ht,Matrix.conjTranspose_smul,star_neg,Complex.star_def]
  simp [smul_smul,Complex.I_mul_I]

end Qatlib.Papers.LindbladSim16.MainResults.Star
