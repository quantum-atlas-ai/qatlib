/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Displacement from the resonant parameter

The same trial giving the gap estimate also charges displacement
of the binomial mean. Elementary field geometry translates it into
a bound on the original interpolation parameter.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Real Set Tunneling
variable {m : ℕ} {d s : ℝ}

/-- The scale stays positive even if the path is extended beyond
the physical parameter interval. -/
theorem scale_ne (hd : 0 < d) (s : ℝ) : 0 < scale d s := by
  by_cases h : s=0
  · subst s; simp [scale,hd]
  exact sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))

/-- The displacement contribution alone controls every gap on the
closed path, including its limiting value at the endpoint. -/
theorem detuning (hm : 0 < m) (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1) :
    (scale d s-spikeFieldGap (4*m) d s) * ((m:ℝ)*(4*bias d s-1)^2) ≤
      2*spikeFieldGap (4*m) d s := by
  have h : Ico (0:ℝ) 1 ⊆
      {t | (scale d t-spikeFieldGap (4*m) d t)*((m:ℝ)*(4*bias d t-1)^2) ≤
        2*spikeFieldGap (4*m) d t} := by
    intro t ht
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    have hu := gain hm hd ht
    have hp := mass_pos (interior hd ht) (show m ≤ 4*m by omega)
    have hv := scale_pos hd ht
    linarith only [hu,mul_nonneg (mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) m)) hp.le]
  have hc : Continuous (scale d) := by unfold scale; fun_prop
  have hb : Continuous (bias d) := by
    exact (hc.sub continuous_id).div (continuous_const.mul hc)
      (fun t => mul_ne_zero two_ne_zero (scale_ne hd t).ne')
  have hg := spike_continuous (4*m) d
  have hh := closure_minimal h (isClosed_le (by fun_prop) (by fun_prop))
  rw [closure_Ico zero_ne_one] at hh
  exact hh hs

private theorem bias_eq (hd : 0 < d) (s : ℝ) :
    scale d s*(4*bias d s-1) = scale d s-2*s := by
  have hp := scale_ne hd s
  unfold bias
  field_simp
  ring

private theorem compare (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1) :
    |(1-s)*d-√3*s| ≤ 3*|scale d s-2*s| := by
  let a := (1-s)*d
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hs.2) hd.le
  have hb := hs.1
  have hs₀ := scale_ne hd s
  have hn : s ≤ scale d s :=
    le_of_sq_le_sq (by rw [scale_sq]; linarith [sq_nonneg a]) hs₀.le
  have hu : scale d s ≤ a+√3*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [scale_sq,add_sq,mul_pow (√3) s,sq_sqrt (by norm_num)]
    change a^2+s^2 ≤ _
    linarith [show 0 ≤ a*(√3*s) by positivity,sq_nonneg s]
  have he : (a-√3*s)*(a+√3*s) = (scale d s-2*s)*(scale d s+2*s) := by
    rw [mul_comm (a-√3*s),← sq_sub_sq,mul_pow (√3) s,sq_sqrt (by norm_num),
      mul_comm (scale d s-2*s),← sq_sub_sq,scale_sq]
    unfold a
    ring
  have he' := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_nonneg (hs₀.le.trans hu),abs_of_nonneg (by positivity :
    0 ≤ scale d s+2*s)] at he'
  apply le_of_mul_le_mul_right _ (hs₀.trans_le hu)
  change |a-√3*s| * (a+√3*s) ≤ _
  rw [he']
  linarith only [mul_le_mul_of_nonneg_left
    (show scale d s+2*s ≤ 3*(a+√3*s) by linarith) (abs_nonneg (scale d s-2*s))]

/-- Distance to the field-dependent resonant point is at most
three times the mismatch of the rescaled binomial bias. -/
theorem parameter_error (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1) :
    |s-resonance d| ≤ 3*|4*bias d s-1| := by
  have hh : scale d s ≤ d+√3 := by
    have hu : 0 ≤ (1-s)*d := mul_nonneg (sub_nonneg.mpr hs.2) hd.le
    have hv : (1-s)*d ≤ d := by linarith [mul_nonneg hs.1 hd.le]
    apply le_of_sq_le_sq _ (by positivity)
    rw [scale_sq,add_sq,sq_sqrt (by norm_num)]
    linarith [pow_le_pow_left₀ hu hv 2,pow_le_pow_left₀ hs.1 hs.2 2,
      show 0 ≤ d*√3 by positivity]
  have he : ((1-s)*d-√3*s) = (d+√3)*(resonance d-s) := by
    unfold resonance
    field_simp
    ring
  have hc := compare hd hs
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < d+√3),abs_sub_comm,
    ← bias_eq hd,abs_mul,abs_of_pos (scale_ne hd s)] at hc
  apply le_of_mul_le_mul_left _ (show 0 < d+√3 by positivity)
  linarith only [hc,mul_le_mul_of_nonneg_right hh (abs_nonneg (4*bias d s-1))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
