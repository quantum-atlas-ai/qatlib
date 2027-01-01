/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.SmallMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unconditional Fourier error is smaller than two fifths of either branch weight
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs

private theorem scale (hp : 0 < P) (hl : 0 < φ) (hu : φ ≤ 1/4) (he : (P:ℝ)*φ = f) :
    1-threshold f ≤ 2/5*meanSin P φ ∧ 1-threshold f ≤ 2/5*(1-meanSin P φ) := by
  have hf : 0 < f := by rw [← he]; positivity
  have hd := denominator hl.le hu
  have hs : 0 < sin (2*(pi*φ)) := by linarith
  have hh : 40*f ≤ 10*P*sin (2*(pi*φ)) := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) P)]
  have hv : |2/5*(sin (4*pi*f)/(4*P*sin (2*(pi*φ))))| ≤ |sin (4*pi*f)|/(40*f) := by
    rw [show 2/5*(sin (4*pi*f)/(4*P*sin (2*(pi*φ)))) =
        sin (4*pi*f)/(10*P*sin (2*(pi*φ))) by field_simp; ring,
      abs_div, abs_of_pos (by positivity : 0 < 10*(P : ℝ)*sin (2*(pi*φ)))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hh
  rw [threshold, moment hp hl hu he]
  constructor <;> linarith only [(abs_le.mp hv).1, (abs_le.mp hv).2]

/-- This is stronger than the unconditional nearest-bin theorem where
needed. Near zero we use all three admissible bins. -/
theorem weighted (hp : 4 ≤ P) (hl : 0 < φ) (hu : φ ≤ 1/4) :
    let f := (P:ℝ)*φ
    let e := 1-mass φ (near (P := P) f)
    e < 2/5 * meanSin P φ ∧ e < 2/5 * (1-meanSin P φ) := by
  intro f e
  have hn : 0 < P := by omega
  have hf : 0 < f := by unfold f; positivity
  rcases le_or_gt f (1/4) with hm | hm
  · obtain ⟨ha,hb⟩ := small_mean hp hl hu (rfl : (P:ℝ)*φ = f) hm
    have hh := (left_edge hp rfl hf (by linarith)).1 hm
    unfold e
    constructor <;> linarith
  have hh : threshold f < mass φ (near (P := P) f) := by
    rcases lt_or_ge f 1 with h | h
    · exact (left_edge hp rfl hf h).2 hm.le
    exact away hp hl.le hu rfl h
  obtain ⟨ha,hb⟩ := scale hn hl hu (rfl : (P:ℝ)*φ = f)
  exact ⟨(sub_lt_sub_left hh 1).trans_le ha, (sub_lt_sub_left hh 1).trans_le hb⟩

end Qatlib.Papers.QCounting98.MainResults.Conditional
