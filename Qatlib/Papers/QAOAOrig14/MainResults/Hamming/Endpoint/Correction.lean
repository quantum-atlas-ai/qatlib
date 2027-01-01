/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Localization of the first adiabatic correction on the moving prefix
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

private theorem slope_identity (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    let D := longRun hr hδ
    D.B*D.P s = ((1-δ)/(1-(1-δ)*s)) •
      (lift (rightCost n)*D.P s-groundEnergy (D.H s) • D.P s) := by
  let D := longRun hr hδ
  let t := (1-δ)*s
  let k := (1-δ)/(1-t)
  have hp : 0 < 1-t := by unfold t;linarith [(prefix_time hδ hs).2,hδ.1]
  have he : k*(1-t)=1-δ := div_mul_cancel₀ _ hp.ne'
  have hv : D.B = k • (lift (rightCost n)-D.H s) := by
    change (1-δ) • velocity n = k • (lift (rightCost n)-(longRun hr hδ).H s)
    rw [longRun_eq,aux_eq]
    change (1-δ) • velocity n =
      k • (lift (rightCost n)-(lift (spinH0 n)+t • velocity n))
    rw [← he]
    unfold velocity
    module
  have hm : D.H s*D.P s = groundEnergy (D.H s) • D.P s := (D.isolated _ hs).mul_proj
  change D.B*D.P s = k • (lift (rightCost n)*D.P s-groundEnergy (D.H s) • D.P s)
  rw [hv,smul_mul_assoc,sub_mul,hm]

/-- On the ground space the slope acts as a diagonal operator
up to a scalar shift. Thus it preserves exponential row decay. -/
theorem longRun_source (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    Localized ((longRun hr hδ).B*(longRun hr hδ).P s) (12/δ*(n:ℝ)^3) := by
  let D := longRun hr hδ
  have hh := longRun_local hr hδ hs
  have hn := hr.large
  have ht : δ ≤ 1-(1-δ)*s := by linarith [(prefix_time hδ hs).2]
  have h₀ := hδ.1
  have h₁ := sub_pos.mpr hδ.2
  have hu : |(1-δ)/(1-(1-δ)*s)| ≤ 1/δ := by
    rw [abs_of_pos (div_pos h₁ (h₀.trans_le ht)),div_le_div_iff₀ (h₀.trans_le ht) h₀]
    nlinarith
  rw [slope_identity hr hδ hs]
  refine (((hh.cost (by omega)).sub
    (hh.scale (groundEnergy (D.H s)))).scale ((1-δ)/(1-(1-δ)*s))).mono ?_
  have hb : |groundEnergy (D.H s)| ≤ 6*(n:ℝ)^3 := (longRun_energy hr hδ hs).1
  refine (mul_le_mul hu (show 6*(n:ℝ)^3*1+ |groundEnergy (D.H s)| * 1 ≤ 12*(n:ℝ)^3 by
    linarith only [hb]) (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Explicit price of the two inverse factors in the adiabatic correction. -/
def charge (n : ℕ) (δ : ℝ) :=
  12/δ*(n:ℝ)^3+(1+2*invGap n δ+2*invGap n δ^2)*(7*(n:ℝ)^3)

/-- Nonnegative prefactor multiplying the exponentially small interface leakage. -/
theorem charge_nonneg (n : ℕ) (hd : 0 < δ) : 0 ≤ charge n δ := by
  unfold charge invGap
  positivity

/-- The inverse factors cost powers of n and 1/δ, but do not consume
the exponential decay in the middle of the barrier. -/
theorem longRun_correction (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : Localized ((longRun hr hδ).X s) (charge n δ) := by
  let D := longRun hr hδ
  have hd := hδ.1
  have ht : 0 ≤ invGap n δ := by unfold invGap; positivity
  have hm : 0 ≤ 1+invGap n δ := by positivity
  have hn : ‖D.R s‖ ≤ invGap n δ := longRun_norm hr hδ hs
  have hp : ‖D.P s‖ = 1 := (D.isolated s hs).proj_norm
  have hv : ‖D.B‖ ≤ 7*(n:ℝ)^3 := longRun_velocity hr hδ
  have h₁ : ‖D.B*D.P s‖ ≤ 7*(n:ℝ)^3 :=
    (norm_mul_le _ _).trans (by rw [hp,mul_one];exact hv)
  have h₂ : ‖D.R s*(D.B*D.P s)‖ ≤ invGap n δ * (7*(n:ℝ)^3) :=
    (norm_mul_le _ _).trans (mul_le_mul hn h₁ (norm_nonneg _) ht)
  have hx := longRun_inverse hr hδ hs (by positivity) (longRun_source hr hδ hs)
  have hy := longRun_inverse hr hδ hs (by positivity) hx
  have hz := (((longRun_local hr hδ hs).right D.B).right (D.R s)).right (D.R s)
  change Localized (D.X s) _
  rw [Data.X,mul_assoc (D.R s*D.R s),mul_assoc (D.R s) (D.R s)]
  apply (hy.sub hz).mono
  have h₃ : 1*‖D.B‖*‖D.R s‖*‖D.R s‖ ≤ 7*(n:ℝ)^3*invGap n δ*invGap n δ := by
    rw [one_mul]
    exact mul_le_mul (mul_le_mul hv hn (norm_nonneg _) (by positivity)) hn
      (norm_nonneg _) (by positivity)
  unfold charge
  unfold D at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hm,mul_le_mul_of_nonneg_left h₂ hm,h₃]

/-- The mismatch of the actual and confined dynamics on the correction. -/
theorem correction_cost (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖defect n ((1-δ)*s)*(longRun hr hδ).X s‖ ≤ leak n*charge n δ :=
  (longRun_correction hr hδ hs).leakage (charge_nonneg n hδ.1) hr.large (prefix_mem hδ hs)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
