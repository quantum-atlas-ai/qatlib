/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-size kinetic lower estimate and vanishing error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking Filter
open scoped Topology

/-- The cost and kinetic discrepancies vanish uniformly in the weight. -/
theorem error_limit (q : ℕ) : Tendsto (error q) atTop (𝓝 0) := by
  have hi := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₀ := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hi
  have h₁ := tendsto_const_nhds (x := (4*((q:ℝ)+2)+6)) |>.div_atTop hi
  simpa only [error,sqrt_zero,mul_zero,add_zero] using! (h₀.sqrt.const_mul 4).add h₁

private theorem radius_le {w : ℕ} (hn : 0 < n) (hw : w ≤ n) :
    radius n w ≤ √(position n w*(1-position n w))+√(1/(n:ℝ)) := by
  have h := position_bounds hn hw
  have hp := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  let t := position n w*(1-position n w)
  have ht : 0 ≤ t := hp
  change √(t+1/(n:ℝ)) ≤ √t+√(1/(n:ℝ))
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [sq_sqrt ht,sq_sqrt (show 0 ≤ 1/(n:ℝ) by positivity),
    mul_nonneg (sqrt_nonneg t) (sqrt_nonneg (1/(n:ℝ)))]

private theorem factor_error (hn : 0 < n) : 1-factor n ≤ 3/(n:ℝ) := by
  unfold factor
  field_simp
  linarith

/-- The diagonal lower estimate of the true kinetic energy differs
from the kinetic profile by at most the common error on the low side. -/
theorem kinetic_cost (q : ℕ) {w : ℕ} (hn : 1000000 ≤ n) (hw : w ≤ n) :
    K (position n w)-error q n ≤ kineticLayer n w := by
  have hp : 0 < n := by omega
  have h₁ := factor_error hp
  have h₂ := mul_le_of_le_one_left (show 0 ≤ radius n w by unfold radius; positivity)
    (factor_bounds hn).2
  have h₃ : 0 ≤ 4*((q:ℝ)+2)/n := by positivity
  have h₄ : 6/(n:ℝ) = 2*(3/(n:ℝ)) := by ring
  rw [K,error,add_div,kineticLayer]
  linarith only [h₁,h₂,h₃,h₄,radius_le hp hw]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
