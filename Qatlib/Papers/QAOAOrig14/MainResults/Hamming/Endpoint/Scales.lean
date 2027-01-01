/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Continuation
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Polynomial costs for a movable terminal distance
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Filter
open scoped Topology
variable {a : ℝ}

/-- A finite cutoff chosen with a freely specified positive tolerance. -/
def stop (a : ℝ) (n : ℕ) := a/(n:ℝ)^10

/-- This prefix satisfies the strict endpoint conditions eventually. -/
theorem stop_zero (a : ℝ) : Tendsto (stop a) atTop (𝓝 0) := by
  exact (tendsto_const_nhds (x := a)).div_atTop
    ((tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp tendsto_natCast_atTop_atTop)

/-- At fixed positive tolerance, the cutoff distance eventually lies between zero and one. -/
theorem stop_inside (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, stop a n ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [(stop_zero a).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with n hh hn
  exact ⟨by unfold stop; positivity,hh⟩

/-- Exact interface numerator at the chosen cutoff. -/
theorem charge_formula (hn : 0 < n) (ha : 0 < a) :
    charge n (stop a n) =
      12/a*(n:ℝ)^13+7*(n:ℝ)^3+112/a*(n:ℝ)^16+896/a^2*(n:ℝ)^29 := by
  unfold charge invGap stop
  field_simp
  ring

/-- Exact inverse-time numerator. The exponent is sufficient, not asserted optimal. -/
theorem price_formula (hn : 0 < n) (ha : 0 < a) :
    price n (stop a n) = 1792/a^2*(n:ℝ)^29+1204224/a^3*(n:ℝ)^45 := by
  unfold price invGap stop
  field_simp
  ring

/-- Both inverse factors in the interface error are absorbed by the barrier. -/
theorem charge_zero (ha : 0 < a) :
    Tendsto (fun n => leak n*charge n (stop a n)) atTop (𝓝 0) := by
  have h := ((((polynomial_leak 13).const_mul (12/a)).add
    ((polynomial_leak 3).const_mul 7)).add
    ((polynomial_leak 16).const_mul (112/a))).add
    ((polynomial_leak 29).const_mul (896/a^2))
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [charge_formula hn ha]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
