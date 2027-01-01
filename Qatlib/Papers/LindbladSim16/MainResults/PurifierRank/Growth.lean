/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Sector

@[expose] public section

/-!
# Any cutoff of the proposed order eventually leaves too few purifier states
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PurifierRank

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Papers.LindbladSim16.MainResults.Mirror

variable {n r h : ℕ} {I A B : Type}

open Filter

/-- Even with an arbitrary fixed prefactor in the logarithmic cutoff,
the number of time slots eventually exceeds sixteen times the dimension
of a register containing one bit per retained slot. -/
theorem short_register (C : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ h : ℕ,
      (h:ℝ) ≤ C * (Real.log r / Real.log (Real.log r)) → 16*2^h ≤ r := by
  have ht : Tendsto (fun r : ℕ => Real.log (r:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun r : ℕ => Real.log (Real.log (r:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 8),
    ht'.eventually (eventually_ge_atTop (2*C)),ht'.eventually (eventually_gt_atTop 0)]
    with r hr ha hb hc
  intro h hh
  have hs : (h:ℝ) ≤ Real.log r / 2 := by
    refine hh.trans ?_
    rw [←mul_div_assoc,div_le_div_iff₀ hc zero_lt_two]
    linarith only [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ Real.log r by linarith only [ha])]
  have hl : (2:ℝ)^(h+4) ≤ r := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    have hu : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    exact (mul_le_of_le_one_right (by positivity) hu).trans (by linarith only [hs,ha])
  rw [pow_add,mul_comm] at hl
  exact_mod_cast hl

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
