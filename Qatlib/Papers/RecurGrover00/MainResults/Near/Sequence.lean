/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Near.Angles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Quadratic gain without literal equality of phases in a shrinking window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Near

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Match

/-- The time spent in the unequal-angle construction has the optimal
square-root order in the small reference weight. -/
theorem order {d : ℝ} (hd : 0 < d) (hu : d < pi/2) (n : ℕ) (hn : d*n = pi/2) :
    1/4 ≤ n * sqrt (weight d) ∧ n * sqrt (weight d) ≤ pi/4 := by
  obtain ⟨hp,_,hb⟩ := bounds hd hu
  have hs := Real.mul_le_sin hd.le hu.le
  have ha : 0 ≤ sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd.le (by linarith [Real.pi_pos])
  have hx : sin d / 4 ≤ sqrt (weight d) := by
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    nlinarith [high hd hu]
  have hy : sqrt (weight d) ≤ d/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by linarith [Real.one_sub_sq_div_two_le_cos (x := d)]⟩
  have ht := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  rw [show (n:ℝ)*(2/pi*d) = 1 by
    rw [mul_left_comm, mul_comm (n:ℝ),hn];field_simp] at ht
  constructor
  · linarith only [ht,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)]
  · linarith only [hn,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)]

/-- The blanket necessity of phase equality in §V needs a gap qualification.
The input is a normalized unmarked basis vector and the specified phases
differ on every member of the family. -/
theorem mismatch (ε : ℝ) (he : 0 < ε) :
    ∃ (w γ : ℝ) (n : ℕ), 0 < w ∧ w < ε ∧ pi < γ ∧ γ < 2*pi ∧
      Normalized (Example.reference w) ∧ Normalized outside ∧
      mass (good (Example.reference w)) = w ∧ mass (good outside) = 0 ∧
      1/4 ≤ n*sqrt w ∧ n*sqrt w ≤ pi/4 ∧
      3/4 ≤ generalizedSuccess pi γ (Example.reference w) outside n := by
  obtain ⟨n,hn,_,hh⟩ := Example.arbitrarily_small he
  let d := pi/(2*n)
  have hd : 0 < d := by unfold d;positivity
  have hu : d < pi/2 := by
    have hw : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold d
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (n:ℝ))]
    nlinarith [Real.pi_pos]
  have ht : d*n = pi/2 := by
    have hn' : 0 < (n:ℝ) := by positivity
    unfold d
    field_simp
  have ho := order hd hu n ht
  obtain ⟨hp,hq,hb⟩ := bounds hd hu
  change 1-cos d < ε at hh
  have hr : weight d < 1 := by linarith
  refine ⟨weight d,pi+d,n,hp,by linarith,by linarith,by linarith [Real.pi_pos],
    Example.normalized_ref hp.le hr.le,outside_normalized,Example.weight hp.le,
    by simp [mass,good,outside],ho.1,ho.2,?_⟩
  have hf := frequency hd hu
  have h := quarter hp hr (pi+d) n (by rw [hf,ht])
  rw [hf] at h
  rw [readout]
  have hs : 0 < sin d := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  apply le_of_mul_le_mul_left _ (pow_pos hs 2)
  linarith only [h,high hd hu]

end Qatlib.Papers.RecurGrover00.MainResults.Near
