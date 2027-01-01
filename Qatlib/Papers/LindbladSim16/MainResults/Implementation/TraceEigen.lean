/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.TraceCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact maximizing eigenspace certificate for the true effect

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Foundations.PureStateMath.QubitPauli
variable {D m : ℕ} {δ : ℝ}


namespace ShortStep

/-- A nonzero multiple of the projection on the positive centered eigenvalue. -/
def probe : Operator 2 := centered + (radius : ℂ) • (1 : Operator 2)

/-- The certificate is nonzero on an off-diagonal entry. -/
theorem probe_ne : probe ≠ 0 := by
  intro h
  have hh := congrArg (fun M : Operator 2 => (M 1 0).im) h
  norm_num [probe,centered_entries,Matrix.one_apply] at hh

/-- The positive eigenvalue is attained in the operator norm inequality. -/
theorem probe_action :
    (transverse.driftᴴ * transverse.drift) * probe = ((9/8 : ℂ) + radius) • probe := by
  have hs : (radius : ℂ) * radius = (17/64 : ℂ) := by
    rw [←sq,←Complex.ofReal_pow,radius_data.2]
    norm_num
  have ht : transverse.driftᴴ * transverse.drift = centered + (9/8 : ℂ) • (1 : Operator 2) :=
    (sub_add_cancel _ _).symm
  have hp : centered * probe = (radius : ℂ) • probe := by
    rw [probe,mul_add,centered_square,Matrix.mul_smul,mul_one,smul_add,smul_smul,hs,add_comm]
  rw [ht,add_mul,hp,Matrix.smul_mul,one_mul,add_smul,add_comm]

/-- Exact norm using the upper bound by the centered radius and a matching probe. -/
theorem true_norm :
    ‖transverse.driftᴴ * transverse.drift‖ = 9/8 + radius := by
  refine le_antisymm ?_ ?_
  · have h := norm_add_le centered ((9/8 : ℂ) • (1 : Operator 2))
    rw [centered_norm,norm_smul,norm_one,mul_one] at h
    rw [centered,sub_add_cancel] at h
    norm_num at h
    linarith only [h]
  · have h := Matrix.l2_opNorm_mul (transverse.driftᴴ * transverse.drift) probe
    have hs : ‖(9/8 : ℂ) + radius‖ = 9/8 + radius := by
      have hp := radius_data.1
      simpa using Complex.norm_of_nonneg (show 0 ≤ 9/8 + radius by positivity)
    rw [probe_action,norm_smul,hs] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr probe_ne)

/-- The precise defect for every nonnegative step length. -/
theorem true_value (ht : 0 ≤ δ) :
    actual transverse δ = δ^2 * ((9 + Real.sqrt 17)/8) := by
  rw [actual_scale transverse ht,true_norm,radius]
  ring

end ShortStep

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
