/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SwitchLeakage
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SwitchTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An energy-dependent runtime guarantee for the original smooth schedule

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Smooth

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

variable [Nontrivial V]

/-- When M bounds both endpoint norms after a scalar shift, a physical duration of
order M g⁻² log¹²(M/g) suffices for the displayed tolerance. -/
theorem measured (hd : 0 < d) (hx : AtLeast W x d)
    (hg : 0 < g) (h : ∀ r ∈ Icc (0:ℝ) 1, g ≤ pathGap G W r)
    (hm : 0 < M) (hK : 2*(G.maxDegree:ℝ) ≤ M) (hD : width W ≤ M)
    (hL : 1 ≤ -Real.log (g/M)) (ht : duration M g ≤ T) :
    1-(tolerance (g/M))^2 ≤ success G W profile T x := by
  let A := start G M
  let B := finish (relative W x) M
  have hs (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : g ≤ pathGap G (relative W x) r :=
    (h r hr).trans_eq (translated_gap G W x r).symm
  have he : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ _root_.spectrum ℝ (path A B t),
      z ≠ groundEnergy (path A B t) → groundEnergy (path A B t)+g/M ≤ z :=
    excited hm hg hs
  have hh : threshold (g/M) ≤ M*T :=
    (rescaled_duration M g).le.trans (mul_le_mul_of_nonneg_left ht hm.le)
  have hc := profile_properties.1.continuous
  have ht' := switched A B (start_norm hm hK) (finish_norm hm hd.le hx hD) (start_self G M)
    (finish_self _ M) (div_pos hg hm) he hL hh (uniform_norm V) (starts_uniform G hm)
  have hz : Isolated B (groundEnergy B) (g/M) := by
    have hB := he 1 (right_mem_Icc.mpr zero_le_one)
    rw [(interpolation A B).2.2] at hB
    exact isolated_ground (finish_self _ _) (div_pos hg hm) hB
  let v := evolution G (relative W x) profile T 1
  have hu : ‖proj B (groundEnergy B) v-v‖ ≤ tolerance (g/M) := by
    unfold v
    rw [restored G _ hm]
    exact ht'
  rw [success_eq G W x hc,success]
  exact probability (unit G _ hc _ _) (target hm hd hx hz v) hu

/-- A convenient endpoint norm budget, independent of the absolute potential offset. -/
def units (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (W : V → ℝ) :=
  width W + 2*G.maxDegree

omit [DecidableEq V] in
/-- The normalized inverse gap exceeds e on the problem family of (80). -/
theorem logarithm (hc : G.Connected) (hx : AtLeast W x 1) :
    1 ≤ -Real.log (1/scale G W/units G W) := by
  have hs := scale_one hc hx
  have hm : 3 ≤ units G W := by
    rw [units]
    linarith [degree_one hc,lower_width hx]
  rw [← Real.log_inv,inv_div,one_div,div_inv_eq_mul]
  exact (Real.le_log_iff_exp_le (by nlinarith : 0 < units G W*scale G W)).mpr
    (by nlinarith [Real.exp_one_lt_three])

/-- Equation (88) with the energy and graph-degree dependencies restored. -/
theorem corrected (hc : G.Connected) (hx : AtLeast W x 1)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r)
    (ht : factor*units G W*scale G W^2*|Real.log (units G W*scale G W)|^(12:ℕ) ≤ T) :
    1-(tolerance ((units G W*scale G W)⁻¹))^2 ≤ success G W profile T x := by
  have hm : 0 < units G W := by
    rw [units]
    linarith [degree_one hc,lower_width hx]
  have hg := zero_lt_one.trans_le (scale_one hc hx)
  have he : (units G W*scale G W)⁻¹ = 1/scale G W/units G W := by
    rw [mul_inv,one_div,div_eq_mul_inv,mul_comm]
  rw [he]
  apply measured zero_lt_one hx (one_div_pos.mpr hg)
    (fun _ h => equation_80 hc hx hp h) hm _ _ (logarithm hc hx)
  · rwa [duration,one_div,inv_inv,div_inv_eq_mul]
  · rw [units]
    exact le_add_of_nonneg_left (width_nonneg W)
  · rw [units]
    exact le_add_of_nonneg_right (by positivity)

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
