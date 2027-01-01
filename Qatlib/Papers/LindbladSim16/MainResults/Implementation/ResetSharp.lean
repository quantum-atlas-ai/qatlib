/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetReflector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attainment of the off-diagonal norm bound in each dimension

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

/-- The off-diagonal part has the indicated eigenvalue on every vector of the uniform sector. -/
theorem extreme_action (D E : ℕ) :
    (extreme D (E+1) - mainPart (extreme D (E+1))) * project D (E+1) =
      ((2:ℂ) * E / (E+1)) • project D (E+1) := by
  rw [extreme_diagonal,extreme,sub_mul,sub_mul,Matrix.smul_mul,project_square,
    Matrix.smul_mul,Matrix.one_mul]
  have he : (2:ℂ)*E / (E+1) = 2 - 1 - (2*((E+1:ℕ):ℂ)⁻¹ - 1) := by
    push_cast
    have hn : (E:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero E
    field_simp
    ring
  simp only [he,sub_smul,one_smul]

/-- This bound is achieved by a Hermitian operator of norm exactly one, including
when the system is a single qubit. -/
theorem sharp [NeZero D] (E : ℕ) :
    (extreme D (E+1)).IsHermitian ∧ ‖extreme D (E+1)‖ = 1 ∧
    ‖extreme D (E+1) - mainPart (extreme D (E+1))‖ = 2 * E / ((E:ℝ)+1) := by
  refine ⟨extreme_hermitian _ _,extreme_unit,le_antisymm ?_ ?_⟩
  · simpa only [extreme_unit,mul_one] using off_bound (extreme D (E+1))
  · have h := Matrix.l2_opNorm_mul (extreme D (E+1) - mainPart (extreme D (E+1)))
      (project D (E+1))
    rw [extreme_action,norm_smul,show (2:ℂ) * E / (E+1) =
      ((2 * E / ((E:ℝ)+1):ℝ):ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity)] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr project_ne)

/-- For norm-one joint Hamiltonians, the stronger contraction assertion holds in
dimensions one and two, and fails already at dimension three. -/
theorem contraction_iff [NeZero D] (E : ℕ) :
    (∀ H : Joint D (E+1), H.IsHermitian → ‖H‖ = 1 →
      ‖H - mainPart H‖ ≤ 1) ↔ E ≤ 1 := by
  constructor
  · intro h
    obtain ⟨ha,hb,hc⟩ := sharp (D:=D) E
    have hd := h _ ha hb
    rw [hc,div_le_iff₀ (by positivity)] at hd
    exact_mod_cast (show (E:ℝ) ≤ 1 by linarith only [hd])
  · intro he H _ hh
    have ht : (E:ℝ) ≤ 1 := by exact_mod_cast he
    refine (off_bound H).trans ?_
    rw [hh,mul_one,div_le_iff₀ (by positivity)]
    linarith

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
