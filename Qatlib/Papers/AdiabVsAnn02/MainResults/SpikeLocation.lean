/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeDetuning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Location of every finite minimizer

The control is quantitative and does not require a unique minimizer
at any given finite size. The unit-field limit rounds to 0.366. An
alternative field changes the location through the explicit formula.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Real Set Filter Tunneling
open scoped Topology
variable {m : ℕ} {d s : ℝ}

/-- Every minimizing parameter approaches the same field-dependent
location. The squared error times n√n is uniformly bounded whenever
the field stays bounded away from zero. -/
theorem location (hm : 1024 ≤ m) (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1)
    (he : spikeFieldGap (4*m) d s = minimumGap (4*m) d)
    (ht : 320 ≤ min 1 d*√((4*m:ℕ):ℝ)) :
    min 1 d*((4*m:ℕ):ℝ)*√((4*m:ℕ):ℝ)*(s-resonance d)^2 ≤ 23040 := by
  let c := min 1 d
  let r := √((4*m:ℕ):ℝ)
  let g := spikeFieldGap (4*m) d s
  have hc : 0 < c := lt_min zero_lt_one hd
  have hp : 0 < m := by omega
  have hr : 0 < r := by unfold r; positivity
  have hu : r*g ≤ 80 := by
    unfold g r
    rw [he]
    exact (two_sided hm hd).2
  have hg : 4*g ≤ c := by
    apply le_of_mul_le_mul_right _ hr
    change 320 ≤ c*r at ht
    linarith only [hu,ht]
  have hx : c/4 ≤ scale d s-g := by
    have hh : c ≤ 2*scale d s := scale_lower hs
    linarith
  have hy := mul_le_mul_of_nonneg_right hx (show 0 ≤ (m:ℝ)*(4*bias d s-1)^2 by positivity)
  have ht' : c/4*((m:ℝ)*(4*bias d s-1)^2) ≤ 2*g := hy.trans (detuning hp hd hs)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (parameter_error hd hs) 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  have hl : c*(4*m:ℝ)*(s-resonance d)^2 ≤ 288*g := by
    linarith only [ht',mul_le_mul_of_nonneg_left hh (show 0 ≤ c*m by positivity)]
  change c*((4*m:ℕ):ℝ)*r*(s-resonance d)^2 ≤ _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,mul_le_mul_of_nonneg_left hl hr.le]

/-- The precise resonant value for the unit field rounds to the
location reported on page 10. -/
theorem unit_rounding : resonance 1 ∈ Ioo (3655/10000:ℝ) (3665/10000) := by
  have hp : 0 < 1+√3 := by positivity
  have he := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hh : (1732:ℝ)/1000 ≤ √3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    norm_num
  have hu : √3 ≤ (1733:ℝ)/1000 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    norm_num
  unfold resonance
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- A sequence of fields bounded away from zero may vary with the
size. Every minimizing sequence still approaches the corresponding
sequence of resonances. -/
theorem follows_resonance {c : ℝ} (hc : 0 < c) (D u : ℕ → ℝ)
    (hd : ∀ᶠ m : ℕ in atTop, c ≤ min 1 (D m))
    (hu : ∀ᶠ m : ℕ in atTop, u m ∈ Icc (0:ℝ) 1 ∧
      spikeFieldGap (4*m) (D m) (u m) = minimumGap (4*m) (D m)) :
    Tendsto (fun m => u m-resonance (D m)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((320/c)^2))
  have h₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (23040/(c*ε^2)))
  filter_upwards [eventually_ge_atTop 1024,hu,hd,h₁,h₂] with m hm h hd h₁' h₂'
  let r := √((4*m:ℕ):ℝ)
  have hr : r^2 = 4*(m:ℝ) := by unfold r; rw [sq_sqrt (by positivity)]; push_cast; rfl
  have he : 1 ≤ r := by
    apply le_of_sq_le_sq _ (by unfold r; positivity)
    linarith [show (1024:ℝ) ≤ m by exact_mod_cast hm]
  have ht : 320 ≤ c*r := by
    rw [mul_comm,← div_le_iff₀ hc]
    apply le_of_sq_le_sq _ (zero_le_one.trans he)
    change (320/c)^2 ≤ (m:ℝ) at h₁'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp := hc.trans_le (hd.trans (min_le_right _ _))
  have hb := mul_le_mul_of_nonneg_right hd (zero_le_one.trans he)
  have h₀ := location hm hp h.1 h.2 (ht.trans hb)
  have hh : c*(4*m:ℝ)*r*(u m-resonance (D m))^2 ≤ 23040 := by
    change min 1 (D m)*((4*m:ℕ):ℝ)*r*(u m-resonance (D m))^2 ≤ 23040 at h₀
    rw [Nat.cast_mul,Nat.cast_ofNat] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ (4*m:ℝ)*(u m-resonance (D m))^2 by positivity)]
  change 23040/(c*ε^2) < (m:ℝ) at h₂'
  rw [div_lt_iff₀ (by positivity)] at h₂'
  rw [Real.dist_eq,sub_zero]
  by_contra! hf
  have hx := pow_le_pow_left₀ hε.le hf 2
  rw [sq_abs] at hx
  have hy := mul_le_mul_of_nonneg_right he
    (show 0 ≤ c*(4*m:ℝ)*(u m-resonance (D m))^2 by positivity)
  linarith only [hh,hy,h₂',mul_le_mul_of_nonneg_left hx (show 0 ≤ c*m by positivity)]

/-- For each fixed positive field every sequence of minimizing
parameters converges to d divided by d plus the square root of three. -/
theorem location_limit (hd : 0 < d) (u : ℕ → ℝ)
    (hu : ∀ᶠ m : ℕ in atTop, u m ∈ Icc (0:ℝ) 1 ∧
      spikeFieldGap (4*m) d (u m) = minimumGap (4*m) d) :
    Tendsto u atTop (𝓝 (resonance d)) := by
  have h := follows_resonance (lt_min zero_lt_one hd) (fun _ => d) u
    (Eventually.of_forall (fun _ => le_rfl)) hu
  simpa only [sub_add_cancel,zero_add] using h.add_const (resonance d)

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
