/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Ground
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeLocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Detuning at an actual minimizing sequence

The previous gap estimates localize the minimizing interpolation
parameters. The same estimates force the displacement in binomial
standard deviations to tend to zero, which controls the central mass.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Filter Real QuantumSpike Set
open scoped Topology

/-- Squared displacement of the mean divided by m. -/
def detune (m : ℕ) (p : ℝ) := m*(4*p-1)^2

/-- A sequence of actual path minima at fixed field. -/
def Minimizes (d : ℝ) (u : ℕ → ℝ) :=
  ∀ m, u m ∈ Icc (0:ℝ) 1 ∧ spikeFieldGap (4*m) d (u m) = minimumGap (4*m) d

/-- The real square root of the size index increases without bound. -/
theorem grows : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

variable {d : ℝ} {u : ℕ → ℝ}

/-- The earlier upper bound already implies convergence of the gap to zero. -/
theorem tends_zero (hd : 0 < d) :
    Tendsto (fun m : ℕ => minimumGap (4*m) d) atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℕ => √((4*m:ℕ):ℝ)) atTop atTop :=
    grows.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 4*m by omega) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (80:ℝ))).div_atTop hh) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (by positivity : 0 ≤ min 1 d/(384*√((4*m:ℕ):ℝ))).trans (minimum_lower hm hd)
  · filter_upwards [eventually_ge_atTop 1024] with m hm
    exact minimum_upper hm hd

namespace Minimizes

variable (h : Minimizes d u)
include h

/-- The minimizing parameters converge to the resonance. -/
theorem location (hd : 0 < d) : Tendsto u atTop (𝓝 (resonance d)) :=
  location_limit hd u (Eventually.of_forall h)

/-- The single-bit spectral scale evaluated at path minima. -/
theorem scale_limit (hd : 0 < d) :
    Tendsto (fun m => scale d (u m)) atTop (𝓝 (2*resonance d)) := by
  have hc : Continuous (scale d) := by unfold scale;fun_prop
  rw [← resonance_scale hd]
  exact (hc.tendsto _).comp (h.location hd)

/-- The bias tends to one quarter at minimizing points. -/
theorem bias_limit (hd : 0 < d) :
    Tendsto (fun m => bias d (u m)) atTop (𝓝 (1/4)) := by
  have hc : Continuous (bias d) := by
    have hs : Continuous (scale d) := by unfold scale;fun_prop
    exact (hs.sub continuous_id).div (continuous_const.mul hs)
      (fun t => mul_ne_zero two_ne_zero (scale_ne hd t).ne')
  rw [← resonance_bias hd]
  exact (hc.tendsto _).comp (h.location hd)

/-- Every minimizing parameter is eventually interior on its right side. -/
theorem inside (hd : 0 < d) : ∀ᶠ m in atTop, u m ∈ Ico (0:ℝ) 1 := by
  filter_upwards [(h.location hd).eventually (Iio_mem_nhds (resonance_mem hd).2)]
    with m hm
  exact ⟨(h m).1.1,hm⟩

/-- Detuning vanishes even after multiplication by the number of blocks. -/
theorem centered (hd : 0 < d) :
    Tendsto (fun m => detune m (bias d (u m))) atTop (𝓝 0) := by
  have hp := (resonance_mem hd).1
  have hs := (h.scale_limit hd).sub (tends_zero hd)
  have hh := ((tends_zero hd).const_mul 2).div hs (by linarith)
  rw [mul_zero,zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall fun m => by unfold detune;positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ),
      hs.eventually (Ioi_mem_nhds (show 0 < 2*resonance d-0 by linarith))] with m hm he
    apply (le_div_iff₀' he).mpr
    have hv := detuning hm hd (h m).1
    rw [(h m).2] at hv
    exact hv

end Minimizes

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
