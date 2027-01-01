/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Physical
public import Qatlib.Papers.RecurGrover00.MainResults.DiscreteReadout

@[expose] public section

/-!
# Real-time peak phases and the first admissible integer neighborhood
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Schedule

open Word Modes Profile
open Real (pi sqrt sin cos)
variable {d : ℝ}

/-- Shift the phase by a multiple of π so the peak time is nonnegative. -/
def turns (φ : ℝ) : ℤ := ⌊φ/pi + 1/2⌋

/-- A phase representative for an admissible peak time. -/
def principal (φ : ℝ) : ℝ := φ - turns φ * pi

/-- Equation (4.18), evaluated on the selected representative of the phase. -/
def time (d φ : ℝ) : ℝ := (pi-2*principal φ)/(2*d)

/-- Integer number of iterations, with a fixed convention at ties. -/
def steps (d φ : ℝ) : ℕ := ⌊time d φ + 1/2⌋₊

/-- The reduced phase is in an interval of length π. -/
theorem principal_range (φ : ℝ) :
    -(pi/2) ≤ principal φ ∧ principal φ < pi/2 := by
  have hl : (turns φ:ℝ) ≤ φ/pi+1/2 := Int.floor_le _
  have hu : φ/pi+1/2 < (turns φ:ℝ)+1 := Int.lt_floor_add_one _
  have h₁ : ((turns φ:ℝ)-1/2)*pi ≤ φ :=
    (le_div_iff₀ Real.pi_pos).mp (by linarith)
  have h₂ : φ < ((turns φ:ℝ)+1/2)*pi :=
    (div_lt_iff₀ Real.pi_pos).mp (by linarith)
  unfold principal
  constructor <;> linarith

/-- The first admissible peak representative and its exact angle. -/
theorem peak_time (hd : 0 < d) (φ : ℝ) :
    0 ≤ time d φ ∧ time d φ ≤ pi/d ∧ 2*(d*time d φ+principal φ) = pi := by
  obtain ⟨hl,hu⟩ := principal_range φ
  unfold time
  refine ⟨div_nonneg (by linarith) (by positivity), ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    ring

/-- Replacing φ by the reduced representative preserves the whole signal. -/
theorem equivalent (d φ t : ℝ) :
    cos (2*(d*t+principal φ)) = cos (2*(d*t+φ)) := by
  rw [show 2*(d*t+principal φ) = 2*(d*t+φ) - (turns φ:ℝ)*(2*pi) by unfold principal;ring,
    Real.cos_sub_int_mul_two_pi]

/-- Rounding never introduces more than one half of a step of error. -/
theorem rounding (hd : 0 < d) (φ : ℝ) :
    |(steps d φ:ℝ)-time d φ| ≤ 1/2 ∧ (steps d φ:ℝ) ≤ pi/d+1/2 := by
  obtain ⟨hl,hu,_⟩ := peak_time hd φ
  have hm : (steps d φ:ℝ) ≤ time d φ + 1/2 := Nat.floor_le (by linarith)
  have hn : time d φ + 1/2 < (steps d φ:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

end Qatlib.Papers.RecurGrover00.MainResults.Schedule
