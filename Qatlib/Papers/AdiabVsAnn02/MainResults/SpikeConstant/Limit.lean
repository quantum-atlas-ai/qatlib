/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.UpperEnvelope
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.TrialLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp symmetric-sector coefficient in Eq. (33)

The trial bound holds at every minimizing sequence. The upper envelope
uses exact resonance only. The two bounds approach the same finite
constant, which fixes the normalization with respect to n=4m.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open QuantumSpike Real Filter Tunneling
open scoped Topology

/-- Coefficient for √n times the minimum gap at fixed positive field. -/
def coefficient (d : ℝ) := 8 * resonance d * central

/-- Lower envelope chosen on a sequence of actual minimizing points. -/
def lower (d : ℝ) (u : ℕ → ℝ) (m : ℕ) :=
  numerator m d (u m) / denominator m (bias d (u m))

namespace Minimizes

variable {d : ℝ} {u : ℕ → ℝ} (h : Minimizes d u)
include h

/-- The lower and upper envelopes have the same large-m limit. -/
theorem lower_limit (hd : 0 < d) :
    Tendsto (lower d u) atTop (𝓝 (4 * resonance d * central)) := by
  have ht := (h.numerator_limit hd).div (h.denominator_limit hd) (by norm_num)
  rw [show 3*resonance d*central/(3/4) = 4*resonance d*central by ring] at ht
  exact ht

/-- Eventual lower comparison using the physical minimizer at each size. -/
theorem lower_bound (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, lower d u m ≤ √(m:ℝ) * minimumGap (4*m) d := by
  filter_upwards [h.inside hd,eventually_gt_atTop (0:ℕ),
    (h.denominator_limit hd).eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 3/4))]
    with m hs hm hw
  rw [lower,div_le_iff₀ hw,← (h m).2]
  exact trial_comparison hm hd hs

end Minimizes

/-- The exact coefficient for every fixed positive strength d of the
driver, with the minimum over the full physical interpolation interval. -/
theorem minimum_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun m : ℕ => √((4*m:ℕ):ℝ) * minimumGap (4*m) d) atTop (𝓝 (coefficient d)) := by
  choose u h using fun m => spike_attains (4*m) d
  have hu : Minimizes d u := h
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu.lower_limit hd)
    (upper_limit d) (hu.lower_bound hd) (upper_bound hd)
  have hh := he.const_mul 2
  rw [show 2*(4*resonance d*central) = coefficient d by unfold coefficient;ring] at hh
  apply hh.congr
  intro m
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

/-- Unit field gives the normalization compatible with the reported
large-size minimizing position. -/
theorem unit_limit :
    Tendsto (fun m : ℕ => √((4*m:ℕ):ℝ) * minimumGap (4*m) 1) atTop
      (𝓝 (8 / (1 + √3) * (√2 / (√3 * √π)))) := by
  have he := minimum_limit zero_lt_one
  rwa [coefficient,resonance,central,← mul_div_assoc (8:ℝ) 1 (1+√3),mul_one] at he

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
