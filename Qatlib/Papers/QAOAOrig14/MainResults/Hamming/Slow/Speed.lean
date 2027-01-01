/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Norm
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Duration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A short-duration bound for the Schrödinger state

The derivative of the full ket has norm at most the duration
times the operator norm of the interpolating Hamiltonian.
Integration over the unit interval bounds its distance from
the actual uniform input.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic Set Filter Topology
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution

variable {n : ℕ}

/-- Distance between the final and initial physical states. -/
theorem distance_bound (hn : 3 ≤ n) {T : ℝ} (hT : 0 ≤ T) :
    ‖run n T 1 - uniform (Fin n)‖ ≤ T * (4*((n:ℝ)+1)^3) := by
  rw [← run_zero n T]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := run n T) (f' := fun t => (-Complex.I * (T:ℂ)) • path n t (run n T t))
    (fun t _ => (state_derivative (path_continuous n) T (uniform _) t).hasDerivWithinAt) ?_
  intro t ht
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hT]
  apply mul_le_mul_of_nonneg_left _ hT
  refine ((path n t).le_opNorm (run n T t)).trans ?_
  rw [run_norm,mul_one]
  exact path_bound hn (Ico_subset_Icc_self ht)

/-- A quantitative estimate on the particular inverse-polynomial schedule. -/
theorem short_distance (hn : 3 ≤ n) :
    ‖run n (duration n) 1 - uniform (Fin n)‖ ≤ 4/((n:ℝ)+1) := by
  apply (distance_bound hn (duration_pos n).le).trans
  unfold duration
  exact le_of_eq (by field_simp)

/-- The final state approaches its own input in Hilbert norm. -/
theorem close_to_input :
    Tendsto (fun n : ℕ => ‖run n (duration n) 1 - uniform (Fin n)‖) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop size_limit)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact short_distance hn

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
