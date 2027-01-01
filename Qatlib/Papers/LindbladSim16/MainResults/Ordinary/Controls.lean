/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Area

@[expose] public section

/-!
# Bounding all address and Boolean preprocessing widths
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

theorem trial_bits (ha : width a ≤ n) (b h : ℕ) :
    Proposal.trialBits a b h ≤ area b h * (5+n) := by
  rw [Proposal.trialBits,space_eq,space_eq,mul_one]
  obtain ⟨hs,hb,_⟩ := area_low b h
  have hv := Nat.mul_le_mul (show h ≤ area b h by omega) ha
  linarith only [hv,hs,hb,width_bound (h+1),area_one b h]

theorem record_bits (m q b h : ℕ) :
    Proposal.recordBits m q b h ≤ area b h * (10+3*letters m q) := by
  have hw := alphabet m q
  rw [Meters.size] at hw
  rw [Proposal.recordBits,space_eq]
  have hu : width (Fintype.card (Option (Fin m))) ≤ letters m q := by omega
  have hv : width (Fintype.card (Label m q)) ≤ letters m q := by omega
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  linarith only [trial_bits hu b h,trial_bits hv b h,Nat.mul_le_mul hh hv]

theorem active_bound (b h : ℕ) : Detector.activationCost h ≤ area b h*5 := by
  have hw : Nat.clog 2 (h+1) ≤ h+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hg := (Nat.mul_le_mul_left h hw).trans (area_high b h)
  rw [Detector.activationCost]
  linarith only [hg,(area_low b h).1]

theorem present_bound (ha : width a ≤ n) (b h : ℕ) :
    Detector.presentCost a h ≤ area b h*(2*n+2) :=
  Nat.mul_le_mul ((Nat.le_succ _).trans (area_low b h).1) (by omega)

theorem signs_bound (m q b h : ℕ) :
    Detector.signsCost m q b h ≤ area b h*(46+14*letters m q) := by
  have hu : Detector.outBits m b h + Detector.innerBits m q b h =
      Proposal.recordBits m q b h := rfl
  have hw := alphabet m q
  rw [Meters.size] at hw
  have hv : width (Fintype.card (Label m q)) ≤ letters m q := by omega
  rw [Detector.signsCost,Detector.inBits]
  linarith only [hu,present_bound hv b h,area_one b h,record_bits m q b h]

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
