/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Frame
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightDriver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A real orthogonal change of coordinates on each two-state system

The first column is the selected state, with smaller amplitude on the
costly outcome. The second column fixes the sign of the excitation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

/-- Amplitude on the costly outcome, for longitudinal polarization p. -/
def left (p : ℝ) := √((1-p)/2)

/-- Amplitude on the other outcome. -/
def right (p : ℝ) := √((1+p)/2)

/-- Signed orthogonal matrix for one bit. -/
def localU (p : ℝ) (z t : Bool) :=
  if z then (if t then -left p else right p) else (if t then right p else left p)

/-- Longitudinal bit observable with value one at false. -/
def pole (z : Bool) := 1-2*(bitToNat z:ℝ)

variable {p r : ℝ}

/-- Normalized probabilities underlying the two columns. -/
theorem amplitudes (hp : p ∈ Set.Icc (0:ℝ) 1) :
    left p^2 = (1-p)/2 ∧ right p^2 = (1+p)/2 :=
  ⟨sq_sqrt (by linarith only [hp.2]),sq_sqrt (by linarith only [hp.1])⟩

/-- The half-angle product is the transverse component. -/
theorem left_right (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1) :
    2*left p*right p = r := by
  apply (sq_eq_sq₀ (by unfold left right; positivity) hr).mp
  rw [mul_pow,mul_pow,(amplitudes hp).1,(amplitudes hp).2]
  linarith only [hc]

/-- This orthogonal change of coordinates is symmetric. -/
theorem local_symm (p : ℝ) (z t : Bool) : localU p z t = localU p t z := by
  cases z <;> cases t <;> rfl

/-- Two applications recover the original bit. -/
theorem local_product (hp : p ∈ Set.Icc (0:ℝ) 1) (z t : Bool) :
    (∑ b : Bool, localU p z b * localU p b t) = if z=t then 1 else 0 := by
  obtain ⟨ha,hb⟩ := amplitudes hp
  cases z <;> cases t <;> simp [localU] <;> linarith only [ha,hb]

private theorem products (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1) :
    r*left p = (1-p)*right p ∧ r*right p = (1+p)*left p := by
  obtain ⟨ha,hb⟩ := amplitudes hp
  have ua : r*left p = (1-p)*right p := by
    rw [← left_right hp hr hc]
    linarith only [congrArg (· * right p) ha]
  have ub : r*right p = (1+p)*left p := by
    rw [← left_right hp hr hc]
    linarith only [congrArg (· * left p) hb]
  exact ⟨ua,ub⟩

/-- Longitudinal observable in the new coordinates. -/
theorem local_pole (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1)
    (z t : Bool) :
    pole z*localU p z t = -p*localU p z t*pole t + r*localU p z (!t) := by
  obtain ⟨ua,ub⟩ := products hp hr hc
  cases z <;> cases t <;> simp [localU,pole,bitToNat] <;> linarith only [ua,ub]

/-- Transverse flip in the new coordinates. -/
theorem local_flip (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1)
    (z t : Bool) :
    localU p (!z) t = r*localU p z t*pole t + p*localU p z (!t) := by
  obtain ⟨ua,ub⟩ := products hp hr hc
  cases z <;> cases t <;> simp [localU,pole,bitToNat] <;> linarith only [ua,ub]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
