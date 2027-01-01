/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform convergence and trials near each continuum optimum

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Logarithmic multiplicity corrections at scale n. -/
theorem log_limit : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hv := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu
  have hw : Tendsto (fun n : ℕ => 1+(n:ℝ)⁻¹) atTop (𝓝 (1+0:ℝ)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hh := hv.mul hw
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change log ((n:ℝ)+1)/((n:ℝ)+1)*(1+(n:ℝ)⁻¹) = _
  field_simp

/-- A single threshold for all finite Hamming layers. -/
theorem uniform_energy (ha : 0 ≤ a) (he : 0 < E) :
    ∀ᶠ n in atTop, ∀ i ≤ n,
      |finiteEnergy a n i-freeEnergySym 3 a (fraction n i)| < E := by
  have hv := (tendsto_const_nhds (x := (20:ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (log_limit.const_mul a)
  rw [mul_zero,add_zero] at hv
  filter_upwards [eventually_gt_atTop 0,hv.eventually (gt_mem_nhds he)] with n hn hh
  intro i hi
  apply (finite_bound ha hn hi).trans_lt
  rw [add_div,mul_div_assoc]
  exact hh

/-- A grid approximation to any chosen limiting weight. -/
def layerNear (x : ℝ) (n : ℕ) := ⌊x*n⌋₊

/-- The approximating grid point is a physical Hamming layer. -/
theorem layer_le (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : layerNear x n ≤ n := by
  unfold layerNear
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (by positivity) hx.2

/-- Arbitrarily good finite comparison layers are available at all
sufficiently large sizes. -/
theorem nearby (ha : 0 ≤ a) (hx : x ∈ Set.Icc (0:ℝ) 1) (he : 0 < E) :
    ∀ᶠ n in atTop, finiteEnergy a n (layerNear x n) < freeEnergySym 3 a x+E := by
  have ht : Tendsto (fun n => fraction n (layerNear x n)) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.1).comp tendsto_natCast_atTop_atTop
  have hu := ((free_cont a).tendsto x).comp ht
  have hp : 0 < E/2 := half_pos he
  filter_upwards [uniform_energy ha hp,hu.eventually (gt_mem_nhds
    (lt_add_of_pos_right _ hp))] with n hn hb
  have hh := (abs_lt.mp (hn _ (layer_le hx n))).2
  change freeEnergySym 3 a (fraction n (layerNear x n)) < _ at hb
  linarith only [hb,hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
