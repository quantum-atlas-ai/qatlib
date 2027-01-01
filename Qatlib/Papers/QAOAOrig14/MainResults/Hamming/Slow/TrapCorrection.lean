/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Localized adiabatic correction in the original energy scale
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


private theorem slope_identity (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    let D := early hr hδ
    D.B*D.P s = ((1-δ)/(1-(1-δ)*s)) •
      (lift (rightCost n)*D.P s-groundEnergy (D.H s) • D.P s) := by
  let D := early hr hδ
  let t := (1-δ)*s
  let k := (1-δ)/(1-t)
  have hp : 0 < 1-t := by unfold t;linarith [(prefix_time hδ hs).2,hδ.1]
  have he : k*(1-t)=1-δ := div_mul_cancel₀ _ hp.ne'
  have hv : D.B = k • (lift (rightCost n)-D.H s) := by
    change (1-δ) • velocity n = k • (lift (rightCost n)-(early hr hδ).H s)
    rw [early_eq,aux_eq]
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
theorem early_source (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    Localized ((early hr hδ).B*(early hr hδ).P s) (12/δ*(n:ℝ)^3) := by
  let D := early hr hδ
  have hh := early_local hr hδ hs
  have hn := hr.1
  have ht : δ ≤ 1-(1-δ)*s := by linarith [(prefix_time hδ hs).2]
  have h₀ := hδ.1
  have h₁ := sub_pos.mpr hδ.2
  have hu : |(1-δ)/(1-(1-δ)*s)| ≤ 1/δ := by
    rw [abs_of_pos (div_pos h₁ (h₀.trans_le ht)),div_le_div_iff₀ (h₀.trans_le ht) h₀]
    nlinarith
  rw [slope_identity hr hδ hs]
  refine (((hh.cost (by omega)).sub
    (hh.scale (groundEnergy (D.H s)))).scale ((1-δ)/(1-(1-δ)*s))).mono ?_
  have hb : |groundEnergy (D.H s)| ≤ 6*(n:ℝ)^3 := (early_energy hr hδ hs).1
  refine (mul_le_mul hu (show 6*(n:ℝ)^3*1+ |groundEnergy (D.H s)| * 1 ≤ 12*(n:ℝ)^3 by
    linarith only [hb]) (by positivity) (by positivity)).trans_eq ?_
  ring

/-- The correction to the adiabatic projection is exponentially
small throughout the same strip, with only a cubic prefactor. -/
theorem early_correction (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    Localized ((early hr hδ).X s) ((12/δ+21)*(n:ℝ)^3) := by
  let D := early hr hδ
  have hd := hδ.1
  have hn := inverse_norm hr hδ hs
  have hp : ‖D.P s‖ = 1 := (D.isolated s hs).proj_norm
  have hv : ‖D.B‖ ≤ 7*(n:ℝ)^3 := early_velocity hr hδ
  have h₁ : ‖D.B*D.P s‖ ≤ 7*(n:ℝ)^3 :=
    (norm_mul_le _ _).trans (by rw [hp,mul_one];exact hv)
  have h₂ : ‖D.R s*(D.B*D.P s)‖ ≤ 7*(n:ℝ)^3 :=
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)).trans h₁
  have hx := early_inverse hr hδ hs (by positivity) (early_source hr hδ hs)
  have hy := early_inverse hr hδ hs (by positivity) hx
  have hz := (((early_local hr hδ hs).right D.B).right (D.R s)).right (D.R s)
  change Localized (D.X s) _
  rw [Data.X,mul_assoc (D.R s*D.R s),mul_assoc (D.R s) (D.R s)]
  apply (hy.sub hz).mono
  have h₃ : 1*‖D.B‖*‖D.R s‖*‖D.R s‖ ≤ 7*(n:ℝ)^3 := by
    rw [one_mul]
    exact ((mul_le_of_le_one_right (by positivity) hn).trans
      (mul_le_of_le_one_right (norm_nonneg _) hn)).trans hv
  unfold D at *
  linarith only [h₁,h₂,h₃]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
