/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A growing subexponential run that does not concentrate exactly at weight n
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

/-- Every sufficiently high fixed power is an example, with the same units
of time as the original symmetric interpolation. -/
theorem power_window {k : ℕ} (hk : 45 < k) : Window (fun n : ℕ => (n:ℝ)^k) := by
  constructor
  · have h := (tendsto_pow_atTop (show k-45 ≠ 0 by omega)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n:ℝ)^(k-45) = (n:ℝ)^k/(n:ℝ)^45
    rw [pow_sub₀ (n:ℝ) (by positivity) hk.le,div_eq_mul_inv]
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (k:ℝ)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change k*(log (n:ℝ)^1/(1*(n:ℝ)+0))=log ((n:ℝ)^k)/(n:ℝ)
  rw [log_pow,pow_one,one_mul,add_zero,mul_div_assoc]

/-- Concrete physical polynomial duration. -/
def exampleTime (n : ℕ) := (n:ℝ)^46

/-- The explicit example is growing with zero exponential rate.
Both Hamming weights have asymptotic probability one half. -/
theorem example_split :
    SlowDuration exampleTime ∧
    Tendsto (fun n => layer n n (exampleTime n)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => layer n (n-1) (exampleTime n)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => lowerMass n (exampleTime n)) atTop (𝓝 0) :=
  ⟨(power_window (by decide : 45 < 46)).slow,(power_window (by decide : 45 < 46)).split⟩

/-- Negative result for the exact-layer reading of the passage in Section VI.
This does not negate the relative-weight concentration statement. -/
theorem not_exact :
    ¬∀ T : ℕ → ℝ, SlowDuration T →
      Tendsto (fun n => layer n n (T n)) atTop (𝓝 1) := by
  intro h
  have hf := tendsto_nhds_unique example_split.2.1 (h exampleTime example_split.1)
  norm_num at hf

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
