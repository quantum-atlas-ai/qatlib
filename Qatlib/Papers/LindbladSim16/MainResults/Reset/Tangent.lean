/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Corner

@[expose] public section

/-!
# Discarding the environment in the linear term

The identity and the two terms in the commutator can be traced
out separately. This calculation works for arbitrary operators,
including nonpositive and non-Hermitian input matrices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D E : ℕ}

open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

/-- Discarding the freshly initialized register changes no input. -/
theorem discard_blank (b : Fin E) (X : Operator D) :
    (X ⊗ₖ blank b).traceRight = X := by
  ext i j
  change (∑ a, X i j * (blank b) a a) = X i j
  rw [← Finset.mul_sum]
  exact congrArg (X i j * ·) (blank_density b).2 |>.trans (mul_one _)

/-- Only the block at the initial ancilla value contributes on the left. -/
theorem discard_left (b : Fin E) (H : Joint D E) (X : Operator D) :
    (H * (X ⊗ₖ blank b)).traceRight = block b H * X := by
  ext i j
  simp [Matrix.traceRight,Matrix.mul_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,blank,Matrix.single_apply,block]
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  · simp

/-- The analogous identity for right multiplication. -/
theorem discard_right (b : Fin E) (H : Joint D E) (X : Operator D) :
    ((X ⊗ₖ blank b) * H).traceRight = X * block b H := by
  ext i j
  simp [Matrix.traceRight,Matrix.mul_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,blank,Matrix.single_apply,block]
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  · simp

/-- The derivative at zero duration is a Hamiltonian commutator on the
system alone. -/
theorem discard_bracket (b : Fin E) (H : Joint D E) (u : ℝ) (X : Operator D) :
    (pfComm (exponent H u) (X ⊗ₖ blank b)).traceRight =
      pfComm (exponent (block b H) u) X := by
  simp only [pfComm,exponent,Matrix.smul_mul,Matrix.mul_smul,Matrix.traceRight_sub,
    Matrix.traceRight_smul,discard_left,discard_right]

/-- The dimension-free integral remainder after the commutator term. -/
theorem linear_error {I : Type} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.IsHermitian) (hn : ‖H‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (X : Matrix I I ℂ) :
    (pfConjExp (exponent H u) X 1 - (X + pfComm (exponent H u) X)).traceNorm ≤
      (2*u^2)*X.traceNorm := by
  have he := taylor_le (exponent H u) X (exponent_skew hH u) 1
  rw [pfConjExp_taylor_ad_sum,Fin.sum_univ_two,exponent_norm H hu] at he
  norm_num [Nat.factorial,pfAdPower_succ,pfAdPower_zero] at he
  refine he.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Matrix.traceNorm_nonneg _)
  have hmul : 2 * (u * ‖H‖) ≤ 2 * (u * 1) := by gcongr
  nlinarith [pow_le_pow_left₀ (by positivity) hmul 2]

end Qatlib.Papers.LindbladSim16.MainResults.Reset
