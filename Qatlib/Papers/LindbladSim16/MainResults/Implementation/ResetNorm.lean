/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetInput
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact norm of the offending off-diagonal operator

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


namespace ResetExample

/-- A nonzero multiple of the uniform spectral projector. -/
theorem witness : model + 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun A : Joint 2 3 => A (0,0) (0,1)) h
  norm_num [model,Matrix.one_apply,reflector] at hh

/-- A uniform ancillary state picks out the eigenvalue 4/3. -/
theorem marked : off * (model + 1) = (4/3 : ℂ) • (model + 1) := by
  rw [off,add_mul,mul_add,square,mul_one,Matrix.smul_mul,Matrix.one_mul]
  module

/-- The off-diagonal part need not be a contraction when the full operator has norm one. -/
theorem off_norm : ‖off‖ = 4/3 := by
  refine le_antisymm ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm,norm_smul,norm_one]
    norm_num
  · have h := Matrix.l2_opNorm_mul off (model + 1)
    rw [marked,norm_smul] at h
    norm_num at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr witness)

/-- The two false norm inferences of Appendix A are independent of the
existence of a normalized local approximation with quadratic trace error. -/
theorem survives : model.IsHermitian ∧ ‖model‖ = 1 ∧ 1 < ‖off‖ ∧
    ‖block 0 model‖ < 1 ∧ ∃ G : Operator 2, G.IsHermitian ∧ ‖G‖ = 1 ∧
      ∀ t : ℝ, 0 ≤ t → ∀ X : Operator 2,
        (stage 0 model t X - closed G t X).traceNorm ≤ 4*t^2 * X.traceNorm :=
  ⟨hermitian,norm,by rw [off_norm]; norm_num,by rw [corner]; norm_num,
    local_hamiltonian 0 hermitian norm.le⟩

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
