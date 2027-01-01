/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Reflection
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The resonant ground-state equation with the actual ordered gap

Use the already identified second level at the field-dependent
resonance and conjugate the ground vector by binomial amplitudes.
The scaled gap is the coefficient of the full vector in the resulting
rank-one perturbation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Tunneling Set Matrix

/-- Gap at resonance relative to the unperturbed single-bit gap. -/
def deficit (m : ℕ) (d : ℝ) :=
  spikeFieldGap (4*m) d (resonance d) / scale d (resonance d)

/-- The resonant ground-state equation in comparison coordinates. -/
def Equation (m : ℕ) (z : ℝ) (f : ℕ → ℝ) :=
  ∀ w ≤ 4*m, generator (4*m) (1/4) f w - f w =
    -z * f w - if w=m then (3*m/2)*f m else 0

variable {m : ℕ} {d : ℝ}

private theorem barrier (hd : 0 < d) (m w : ℕ) (f : ℕ → ℝ) :
    wall (4*m) (resonance d) w * f w =
      scale d (resonance d) * (if w=m then (3*m/2)*f m else 0) := by
  rw [wall,show 4*m/4=m by omega,resonance_scale hd]
  split
  · rename_i h
    subst w
    push_cast
    ring
  · ring

/-- A normalized solution exists for the physical value of the gap. -/
theorem equation (hm : 0 < m) (hd : 0 < d) :
    ∃ f : ℕ → ℝ, average (4*m) (1/4) (fun w => f w ^ 2) = 1 ∧
      Equation m (deficit m d) f := by
  let s := resonance d
  have hs : s ∈ Ico (0:ℝ) 1 := ⟨(resonance_mem hd).1.le,(resonance_mem hd).2⟩
  have hb := resonance_bias hd
  have hp := interior hd hs
  obtain ⟨u,hu,he,_⟩ := separated (spikeField_isHermitian (4*m) d s)
    (by rw [Fintype.card_fin];omega)
  have hv := second_eq hm hd hu
  obtain ⟨f,rfl⟩ := represent hp u
  let E := mean (dress (4*m) (bias d s) f) (spikeField (4*m) d s)
  change E + spikeFieldGap (4*m) d s = offset (4*m) d s + scale d s at hv
  change bias d s = 1/4 at hb
  refine ⟨f,?_,?_⟩
  · rw [← hb,← QuantumSpike.norm hp]
    exact hu.1
  rw [transform hd hs] at he
  intro w hw
  have hx : operator (4*m) d s f w = E * f w := by
    have h₁ := congrFun he ⟨w,by omega⟩
    change root (4*m) (bias d s) w * operator (4*m) d s f w =
        E * (root (4*m) (bias d s) w * f w) at h₁
    rw [mul_left_comm E] at h₁
    exact mul_left_cancel₀ (root_pos hp hw).ne' h₁
  rw [operator,hb,barrier hd] at hx
  have heq : scale d s * deficit m d = spikeFieldGap (4*m) d s :=
    mul_div_cancel₀ _ (scale_pos hd hs).ne'
  apply mul_left_cancel₀ (scale_pos hd hs).ne'
  linarith only [hx,congrArg (fun a => a*f w) hv,congrArg (fun a => a*f w) heq]

/-- The coarse order estimate gives uniform smallness of the squared
deficit in the resolvent argument. -/
theorem small (hm : 1024 ≤ m) (hd : 0 < d) :
    0 < deficit m d ∧ (m:ℝ) * deficit m d ^ 2 ≤ 400 := by
  let s := resonance d
  have hs := resonance_mem hd
  have ht : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hp := scale_pos hd ht
  have hh : 0 < m := by omega
  have hl := gap_lower hh hd ⟨ht.1,ht.2.le⟩
  have hz : 0 < deficit m d := div_pos (lt_of_lt_of_le (by positivity) hl) hp
  have hu : deficit m d ≤ 40/Real.sqrt ((4*m:ℕ):ℝ) :=
    (div_le_iff₀' hp).mpr (resonance_upper hm hd)
  have h := pow_le_pow_left₀ hz.le hu 2
  rw [div_pow,Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at h
  push_cast at h
  exact ⟨hz,by linarith only [h]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
