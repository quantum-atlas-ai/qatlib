/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Simulation

@[expose] public section

/-!
# A common size bound for the two proposal records
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (width width_bound denseCost binary_size space_eq)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

variable {m q b h k u a n : ℕ}

/-- Number of slots times a bound covering both time and count costs. -/
def area (b h : ℕ) := (h+1)*(b+h+1)

/-- A polynomial upper bound for all letter widths. -/
def letters (m q : ℕ) := (m+1)+(1+q+m*q^2)+4

theorem area_one (b h : ℕ) : 1 ≤ area b h := by
  unfold area
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem area_low (b h : ℕ) :
    h+1 ≤ area b h ∧ h*b ≤ area b h ∧ (h+1)^2 ≤ area b h ∧
      (h+1)*(b+1) ≤ area b h := by
  unfold area
  exact ⟨Nat.le_mul_of_pos_right _ (by omega),
    Nat.mul_le_mul (Nat.le_succ _) (by omega),
    by rw [sq]; exact Nat.mul_le_mul_left _ (by omega),
    Nat.mul_le_mul_left _ (by omega)⟩

theorem area_high (b h : ℕ) : h*(h+1) ≤ area b h := by
  exact (Nat.mul_le_mul_right (h+1) (Nat.le_succ h)).trans
    (by simpa only [sq] using (area_low b h).2.2.1)

theorem alphabet (m q : ℕ) :
    Meters.size m q ≤ letters m q := by
  rw [Meters.size,Fintype.card_option,Fintype.card_fin,Decomposition.label_count,letters]
  exact (Nat.add_le_add (width_bound _) (width_bound _)).trans (by omega)

theorem port_bound (h : ℕ) : ports (level h) ≤ 4*(h+1) := by
  rw [Bitonic.ports_eq,level]
  by_cases he : h=0
  · subst h
    decide
  · have hi : 1 < h+h+1 := by omega
    have hu := Nat.pow_pred_clog_lt_self one_lt_two hi
    have hp := Nat.clog_pos one_lt_two hi
    rw [←Nat.succ_pred_eq_of_pos hp,pow_succ]
    omega

theorem count_level (h : ℕ) : Nat.clog 2 (h+1) ≤ level h :=
  Nat.clog_mono_right _ (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
