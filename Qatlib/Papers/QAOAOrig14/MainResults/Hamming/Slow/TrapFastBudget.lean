/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapReducedTime
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTracking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A decaying time numerator for the exact cubic prefix
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Constant for the improved prefix estimate. It depends only on
the distance between the end of the prefix and the terminal time. -/
def prefixFactor (δ : ℝ) := 280*(32/δ)^2+1764*(32/δ)^3

private theorem compute {r n δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (hs : r^2 = n) :
    sharpCost (δ/32*n^2) (7*n^3) r =
      28*(32/δ)^2/n + (252*(32/δ)^2+1764*(32/δ)^3)/r := by
  unfold sharpCost
  rw [← hs]
  field_simp
  ring

/-- With the true auxiliary gap and velocity, the time numerator
decays at least as fast as the inverse square root of size. -/
theorem fast_budget (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    sharpCost (early hr hδ).g ‖(early hr hδ).B‖ √(n:ℝ) ≤
      prefixFactor δ/√(n:ℝ) := by
  have hd := hδ.1
  have hn : 0 < n := by have := hr.1;omega
  have hu := early_velocity hr hδ
  have hg := (early hr hδ).positive
  have hp : 0 < √(n:ℝ) := by positivity
  apply le_trans (b := sharpCost (early hr hδ).g (7*(n:ℝ)^3) √(n:ℝ))
  · unfold sharpCost
    gcongr
  change sharpCost (δ/32*(n:ℝ)^2) _ _ ≤ _
  rw [compute hp hd (sq_sqrt (by positivity))]
  have hv : √(n:ℝ) ≤ n := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]⟩
  have hx := div_le_div_of_nonneg_left (by positivity : 0 ≤ 28*(32/δ)^2) hp hv
  refine (add_le_add hx le_rfl).trans_eq ?_
  unfold prefixFactor
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
