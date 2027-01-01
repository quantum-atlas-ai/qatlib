/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Depth

@[expose] public section

/-!
# The analytic gate envelope in the intermediate regime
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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
  (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {s t τ ε : ℝ}

theorem area_bound (τ : ℝ) (he : 0 < ε) :
    let a := budget τ ε
    (area (depth a) (slots a) : ℝ) ≤ 1000000 * length τ ε ^ 2 / Real.log (length τ ε) := by
  intro a
  let L := length τ ε
  have hx : 1 < L := length_gt τ he
  have hp : 0 < L := zero_lt_one.trans hx
  have hd : 0 < Real.log L := Real.log_pos hx
  have hs : 1 ≤ L / Real.log L :=
    (one_le_div hd).mpr ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one))
  have h₀ : (slots a : ℝ)+1 ≤ 500*(L / Real.log L) := by
    have hn : (slots a : ℝ) ≤ 451*(L/Real.log L) := (mesh τ he).2
    linarith only [hs,hn]
  have h₁ : (depth a : ℝ) + slots a + 1 ≤ 2000 * L := by
    have hb : (depth a : ℝ) ≤ 11*L := (mesh τ he).1
    have hh : (slots a : ℝ) ≤ 1804*L := slot_linear τ he
    linarith only [hx,hb,hh]
  rw [area]
  push_cast
  refine (mul_le_mul h₀ h₁ (by positivity) (by positivity)).trans_eq ?_
  unfold L
  ring

/-- Explicit polynomial in the physical width and the two original
input-list lengths. -/
def price (n m q : ℕ) :=
  4000000*polynomial n (letters m q) (12+(n+n+n)*2) + 768*(3*n+1)^3

theorem main_bound (n m q : ℕ) (he : 0 < ε)
    (hl : length (t*s) ε ≤ (4:ℝ)^(n+n+n)) :
    let k := segments s t
    let a := budget (t*s) ε
    (Detector.gates n m q (depth a) (slots a) k:ℝ) ≤
      (price n m q:ℝ)*factor (scale (t*s)) (accuracy ε) := by
  intro k a
  let P := polynomial n (letters m q) (12+(n+n+n)*2)
  let T := scale (t*s)
  let L := length (t*s) ε
  have hx : 1 < L := length_gt _ he
  have hp : 0 < T := time_pos _
  have hd : 0 < Real.log L := Real.log_pos hx
  have hh : 0 ≤ factor T (accuracy ε) := by
    change 0 ≤ T*L^2/Real.log L
    positivity
  have hk : (k:ℝ) ≤ 4*T := short _ _
  have hb : (area (depth a) (slots a):ℝ) ≤ 1000000*L^2/Real.log L :=
    area_bound _ he
  have hv : 4000000 * (P:ℝ) ≤ price n m q := by
    rw [price,Nat.cast_add,Nat.cast_mul]
    exact le_add_of_le_of_nonneg (by norm_num [P]) (by positivity)
  refine (Nat.cast_le.mpr (finite n m q (depth a) k (levels he hl))).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hk hb (by positivity) (by positivity))
    (Nat.cast_nonneg P)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hh)
  change _ ≤ 4000000*(P:ℝ)*(T*L^2 / Real.log L)
  exact le_of_eq (by ring)

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
