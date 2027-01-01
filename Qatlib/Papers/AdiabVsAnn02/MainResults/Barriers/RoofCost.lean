/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Roof
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A uniform allowance for a compact ground-state trial

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- Simple enclosures sufficient for both tails. -/
theorem rates :
    0.0384 ≤ kineticRate ∧ kineticRate ≤ 0.0385 ∧
    1.70 ≤ fourthPower ∧ fourthPower ≤ 1.71 ∧
    1.2 ≤ bias ∧ bias ≤ 1.21 := by
  obtain ⟨hl,hu⟩ := kinetic_bounds
  obtain ⟨hp,hq⟩ := fourth_bounds
  obtain ⟨hx,hy⟩ := bias_bounds
  norm_num [den] at hl hu hp hq hx hy
  exact ⟨by linarith only [hl],by linarith only [hu],by linarith only [hp],
    by linarith only [hq],by linarith only [hx],by linarith only [hy]⟩

/-- A fine mesh keeps nearly the whole nodal mass in the interpolation
lower bound. -/
theorem roof_capacity (hm : (1000:ℝ) ≤ m) :
    0.666*(m:ℝ)^3 ≤ capacity (2*m) (roof m) := by
  rw [capacity,roof_mass,roof_jumps]
  have hh : 1000^2 ≤ (m:ℝ)^2 := by gcongr
  nlinarith only [mul_le_mul_of_nonneg_right hh ((show (0:ℝ) ≤ m from Nat.cast_nonneg m)), (show (0:ℝ) ≤ m from Nat.cast_nonneg m)]

/-- A uniform upper estimate for the second moment suffices once there
are at least a thousand intervals on each side. -/
theorem roof_moment_le (hm : (1000:ℝ) ≤ m) :
    (∑ i ∈ range (2*m+1), (offsetAt m i+1)^2*roof m i^2) ≤ 0.068*(m:ℝ)^5 := by
  rw [roof_moment]
  have hs : (m:ℝ)+1 ≤ 1.001*(m:ℝ) := by linarith
  have hh := pow_le_pow_left₀ (by positivity) hs 5
  rw [mul_pow] at hh
  linarith only [hh,sq_nonneg (m:ℝ),pow_nonneg ((show (0:ℝ) ≤ m from Nat.cast_nonneg m)) 5,(show (0:ℝ) ≤ m from Nat.cast_nonneg m)]

/-- Both the absolute reference shift and the potential are charged
before division by the reduced trial mass. -/
theorem roof_quotient (hm : (1000:ℝ) ≤ m) (hr : 0 < r)
    (he : E ≤ 0.001*r*(m:ℝ)^2) :
    E*mass₁ (2*m) (roof m)+1.6*r/(m:ℝ)^2*(0.068*(m:ℝ)^5)+
      kineticRate*((m:ℝ)^2*r)*jumps (2*m) (roof m) ≤
      (E+0.29*r)*capacity (2*m) (roof m) := by
  have hp : (0:ℝ) < m := by linarith only [hm]
  have hs : 1.6*r/(m:ℝ)^2*(0.068*(m:ℝ)^5) = 0.1088*r*(m:ℝ)^3 := by
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_left (roof_capacity hm) hr.le
  rw [hs,add_mul,show E*capacity (2*m) (roof m) =
      E*(mass₁ (2*m) (roof m)-jumps (2*m) (roof m)) by rfl,roof_jumps]
  linarith only [hh,mul_le_mul_of_nonneg_right rates.2.1
    (show 0 ≤ r*(m:ℝ)^3 by positivity),mul_le_mul_of_nonneg_right he hp.le,
    show 0 ≤ r*(m:ℝ)^3 by positivity]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
