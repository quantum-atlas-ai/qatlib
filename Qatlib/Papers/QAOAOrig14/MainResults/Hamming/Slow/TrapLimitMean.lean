/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mean-square concentration for all growing subexponential durations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Filter
open scoped Topology

/-- For any physical duration growing to infinity at zero exponential
rate, the true terminal Hamming density tends to one in mean square.
First fix δ for the requested accuracy, then send n to infinity. -/
theorem SlowDuration.concentrated {T : ℕ → ℝ} (hT : SlowDuration T) :
    Tendsto (fun n => displacement n (T n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < peak := by unfold peak;positivity
  let δ := min (ε*peak/16) (1/10)
  have hd : δ ∈ Ioc (0:ℝ) (1/10) := ⟨by unfold δ;positivity,min_le_right _ _⟩
  have hr : δ ∈ Ioo (0:ℝ) 1 := ⟨hd.1,by linarith [hd.2]⟩
  have h₀ := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := (hT.prefix hr).add (hT.vanish.const_mul δ)
  have h₂ := h₀.add ((h₁.const_add (4*δ)).const_mul (2*peak))
  have h₃ : 0 + 2*peak*(4*δ+(0+δ*0)) < peak^2*ε := by
    have hh : δ ≤ ε*peak/16 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,
      show 0 < peak^2*ε by positivity]
  filter_upwards [eventually_ready hd.1,hT.1.eventually (eventually_gt_atTop 0),
    h₂.eventually (gt_mem_nhds h₃)] with n hn ht he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (displacement_nonneg _ _)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg peak)
  exact (finite_displacement hn hd ht).trans_lt he

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
