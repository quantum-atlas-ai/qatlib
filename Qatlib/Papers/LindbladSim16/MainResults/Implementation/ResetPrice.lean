/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetTwirl
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator-norm bounds for the two parts of a reset Hamiltonian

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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {D E : ℕ}


namespace ResetExample

/-- Every summand of the twirl has norm bounded by that of the joint operator. -/
theorem rotation_bound (H : Joint D E) (k : Fin E) :
    ‖(kick D k)ᴴ * H * kick D k‖ ≤ ‖H‖ := by
  have h := l2_norm_unitary_le_one (kick_unitary D k)
  have hd : ‖(kick D k)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hd)))

/-- The bound for the diagonal blocks in Appendix A holds without self-adjointness. -/
theorem diagonal_bound [NeZero E] (H : Joint D E) : ‖mainPart H‖ ≤ ‖H‖ := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast NeZero.pos E : 0 < (E:ℝ))
  rw [←Complex.norm_natCast,←norm_smul,←twirl,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => rotation_bound H k)).trans ?_)
  rw [Fin.sum_const,nsmul_eq_mul]

/-- Removing the diagonal blocks is the mean of differences of unitary conjugates.
The zero-frequency term vanishes. -/
theorem cut_sum (H : Joint D (E+1)) :
    ((E+1:ℕ):ℂ) • (H - mainPart H) =
      ∑ k : Fin E, (H - (kick D k.succ)ᴴ * H * kick D k.succ) := by
  rw [smul_sub,←twirl,Fin.sum_univ_succ,kick_zero,Matrix.conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one,Finset.sum_sub_distrib,Fin.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

/-- With E+1 ancilla levels the uniform bound for the off-diagonal part is
2E/(E+1). This includes the zero and one excess level cases. -/
theorem off_bound (H : Joint D (E+1)) :
    ‖H - mainPart H‖ ≤ 2 * E / ((E:ℝ)+1) * ‖H‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,←Nat.cast_succ,
    ←Complex.norm_natCast,←norm_smul,cut_sum]
  refine (norm_sum_le _ _).trans ?_
  have h (k : Fin E) :
      ‖H - (kick D k.succ)ᴴ * H * kick D k.succ‖ ≤ ‖H‖ + ‖H‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (rotation_bound H k.succ))
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [Fin.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A dimension-independent replacement for the bound on the off-diagonal operator. -/
theorem uniform_bound [NeZero E] (H : Joint D E) :
    ‖H - mainPart H‖ ≤ 2 * ‖H‖ :=
  (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add le_rfl (diagonal_bound H))

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
