/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Pairing
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The absolute centered coordinate at and away from resonance

The shifted binomial generator applied to the absolute displacement
has a single defect at the spike. Elsewhere its magnitude is exactly
the displacement of the mean.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Absolute distance in weight from the exceptional layer. -/
def tent (m w : ℕ) : ℝ := |(w:ℝ)-m|

/-- Displacement of the binomial center from the exceptional layer. -/
def shift (m : ℕ) (p : ℝ) := 4*m*p-m

/-- Sum of the two outgoing rates at the exceptional layer. -/
def bend (m : ℕ) (p : ℝ) := m*(1+2*p)

/-- Binomial probability at the spike. -/
def atom (m : ℕ) (p : ℝ) := mass (4*m) p m

/-- The height at every adjacent site changes by exactly one. -/
theorem step_sq (m w : ℕ) : (tent m (w+1) - tent m w)^2 = 1 := by
  unfold tent
  rcases lt_or_ge w m with h|h
  · have ha : (w:ℝ)+1 ≤ m := by exact_mod_cast h
    rw [Nat.cast_succ,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  · have ha : (m:ℝ) ≤ w := by exact_mod_cast h
    rw [Nat.cast_succ,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring

/-- The exact defect of the shifted generator, evaluated weight by weight. -/
theorem defect {m : ℕ} (hm : 0 < m) (p : ℝ) (w : ℕ) :
    generator (4*m) p (tent m) w - tent m w =
      if w=m then -bend m p else if w<m then shift m p else -shift m p := by
  unfold generator tent bend shift
  by_cases he : w = m
  · subst w
    rw [ite_eq_left rfl,Nat.cast_sub hm]
    push_cast
    simp only [sub_self,abs_zero,add_sub_cancel_left,sub_right_comm (m:ℝ) 1,
      zero_sub,abs_neg,abs_one]
    ring
  rw [ite_eq_right he]
  by_cases hw : w = 0
  · subst w
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [ite_eq_left hm]
    push_cast
    rw [abs_of_nonpos (by linarith : (0:ℝ)-m ≤ 0),
      abs_of_nonpos (by linarith : (1:ℝ)-m ≤ 0)]
    ring
  rw [Nat.cast_sub (by omega : 1 ≤ w)]
  push_cast
  rcases lt_or_ge w m with h|h
  · rw [ite_eq_left h]
    have ha : (w:ℝ)+1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (w:ℝ)-m ≤ 0),
      abs_of_nonpos (by linarith : (w:ℝ)+1-m ≤ 0),
      abs_of_nonpos (by linarith : (w:ℝ)-1-m ≤ 0)]
    ring
  · rw [ite_eq_right (not_lt.mpr h)]
    have ha : (m:ℝ)+1 ≤ w := by exact_mod_cast (show m < w by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (w:ℝ)-m),
      abs_of_nonneg (by linarith : 0 ≤ (w:ℝ)+1-m),
      abs_of_nonneg (by linarith : 0 ≤ (w:ℝ)-1-m)]
    ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
