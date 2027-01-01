/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Controls

@[expose] public section

/-!
# Bounding the two sorting networks by the common area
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

/-- Cost per unit of area for one sort, validation scan and readout.
The parameter u bounds the logarithm of the padded slot count. -/
def network (a u : ℕ) :=
  4*(10+6*a)*u^2+13+3*a

theorem comparison (ha : a ≤ n) (b : ℕ) :
    Events.compareCost a b ≤ (10+6*n)*(b+1) := by
  rw [Events.compareCost,Events.width,space_eq]
  linarith only [ha,Nat.zero_le (n*b)]

theorem comparison_layer (ha : a ≤ n) (b h : ℕ) :
    ports (level h)*Events.compareCost a b ≤ area b h*(4*(10+6*n)) :=
  calc
    _ ≤ 4*(h+1)*((10+6*n)*(b+1)) := Nat.mul_le_mul (port_bound _) (comparison ha _)
    _ = ((h+1)*(b+1))*(4*(10+6*n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (area_low b h).2.2.2

theorem scan (b h : ℕ) :
    Events.scanCost b (ports (level h)) ≤ area b h*12 := by
  rw [Events.scanCost,space_eq]
  refine (Nat.mul_le_mul (port_bound h) (show b*1*2+3 ≤ 3*(b+1) by omega)).trans ?_
  linarith only [(area_low b h).2.2.2]

theorem network_bound (ha : a ≤ n) (hu : level h ≤ u) (b : ℕ) :
    Events.price a b (level h) h ≤ area b h * network n u := by
  have ht := Nat.mul_le_mul (comparison_layer ha b h) (Nat.pow_le_pow_left hu 2)
  have hh : h ≤ area b h := (Nat.le_succ _).trans (area_low b h).1
  rw [Events.price,network]
  linarith only [ht,scan b h,area_one b h,Nat.mul_le_mul hh ha]

/-- The complete Boolean calculation is polynomial in the alphabet
size and the sorting depth after the common factor is removed. -/
def logic (a u : ℕ) := 60+16*a+2*network a u

theorem logic_bound (m q b : ℕ) (hu : level h ≤ u) :
    Detector.price m q b h ≤ area b h*logic (letters m q) u := by
  have hs := alphabet m q
  have hp : width (Fintype.card (Option (Fin m))) ≤ letters m q :=
    Nat.le_trans (Nat.le_add_right _ _) hs
  rw [Detector.price,Detector.validateCost,Detector.jumpSize,logic]
  linarith only [active_bound b h,network_bound hp hu b,network_bound hs hu b,
    present_bound hp b h,signs_bound m q b h,area_one b h,(area_low b h).1]

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
