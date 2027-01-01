/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetLie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The printed splitting error survives a noncontractive off-diagonal part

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
open Qatlib.Concepts.TrotterFormula.LieStrang


namespace ResetExample

/-- The commutator only involves the diagonal and full Hamiltonians. -/
theorem commutator [NeZero E] {H : Joint D E} (hn : ‖H‖ ≤ 1) :
    ‖mainPart H * (H - mainPart H) - (H - mainPart H) * mainPart H‖ ≤ 2 := by
  have hd := (diagonal_bound H).trans hn
  have h₁ := (Matrix.l2_opNorm_mul (mainPart H) H).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans hn)
  have h₂ := (Matrix.l2_opNorm_mul H (mainPart H)).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hd)
  rw [mul_sub,sub_mul,sub_sub_sub_cancel_right]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The product approximation next to (115) is valid in all positive dimensions. -/
theorem split_bound [NeZero E] {H : Joint D E} (hh : H.IsHermitian) (hn : ‖H‖ ≤ 1)
    (t : ℝ) :
    ‖HamiltonianEvolution H t -
      HamiltonianEvolution (mainPart H) t * HamiltonianEvolution (H - mainPart H) t‖ ≤ t^2 := by
  have h := lie (main_hermitian hh) (hh.sub (main_hermitian hh)) t
  rw [add_sub_cancel] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (commutator hn)
    (by positivity : 0 ≤ t^2/2)).trans_eq (by ring))

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
