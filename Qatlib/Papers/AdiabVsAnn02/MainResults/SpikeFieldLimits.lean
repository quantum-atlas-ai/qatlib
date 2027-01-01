/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeLocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The role of the field in the location of the spike minimum

The retained convention is a growing field. The gap order is
unchanged, but the interpolation parameter drifts toward one.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Real Set Filter Tunneling
open scoped Topology

/-- The retained spike field gives an inverse-square-root gap even
though its limiting minimizing parameter is different. -/
theorem legacy_order {m : ℕ} (hm : 1024 ≤ m) :
    1/384 ≤ √((4*m:ℕ):ℝ)*spikeGap (4*m) ∧ √((4*m:ℕ):ℝ)*spikeGap (4*m) ≤ 80 := by
  let d := (((4*m:ℕ):ℝ)-1)/2
  have hd : 1 ≤ d := by
    have h : (4:ℝ) ≤ ((4*m:ℕ):ℝ) := by exact_mod_cast show 4 ≤ 4*m by omega
    unfold d
    linarith
  have hh := two_sided hm (zero_lt_one.trans_le hd)
  rw [min_eq_left hd] at hh
  exact hh

/-- Under the retained field (n−1)/2 all minimizing parameters tend
to the final endpoint. The constant 0.366 therefore depends on the
choice of initial field in Section 5. -/
theorem legacy_location (u : ℕ → ℝ)
    (hu : ∀ᶠ m : ℕ in atTop, u m ∈ Icc (0:ℝ) 1 ∧
      spikeGapAt (4*m) (u m) = spikeGap (4*m)) :
    Tendsto u atTop (𝓝 1) := by
  let D (m : ℕ) := (((4*m:ℕ):ℝ)-1)/2
  have hd : ∀ᶠ m : ℕ in atTop, 1 ≤ min 1 (D m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    refine le_min le_rfl ?_
    have h : (4:ℝ) ≤ ((4*m:ℕ):ℝ) := by exact_mod_cast show 4 ≤ 4*m by omega
    unfold D
    linarith
  have ht : Tendsto (fun m => D m+√3) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (a+1))] with m hm
    change a+1 ≤ (m:ℝ) at hm
    unfold D
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m,sqrt_nonneg (3:ℝ)]
  have hr : Tendsto (fun m => resonance (D m)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := √(3:ℝ))).div_atTop ht)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hd] with m hm
    have h : 1 ≤ D m := hm.trans (min_le_right _ _)
    have hp : 0 < D m := zero_lt_one.trans_le h
    unfold resonance
    field_simp
    ring
  have hh := (follows_resonance zero_lt_one D u hd hu).add hr
  simpa only [sub_add_cancel,zero_add] using hh

/-- For unit field, actual minimizing points exist at every size
and any such choice converges to the stated algebraic location. -/
theorem unit_minimizers :
    ∃ u : ℕ → ℝ, (∀ m, u m ∈ Icc (0:ℝ) 1 ∧
      spikeFieldGap (4*m) 1 (u m) = minimumGap (4*m) 1) ∧
      Tendsto u atTop (𝓝 (1/(1+√3))) := by
  choose u h using fun m => spike_attains (4*m) 1
  exact ⟨u,h,location_limit zero_lt_one u (Eventually.of_forall h)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
