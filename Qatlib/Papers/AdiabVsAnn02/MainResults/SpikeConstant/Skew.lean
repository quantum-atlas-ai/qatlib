/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Mirror
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Absolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding the projection of the tent on the linear mode

Odd tests about the half-integer center control the asymmetric tails
without invoking a central limit theorem. The actual projection is
therefore bounded in norm independently of the system size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Inner product of the tent with the unnormalized linear mode. -/
def skew (m : ℕ) := average (4*m) (1/4) (fun w => tent m w * ((w:ℝ)-m))

private def reflectedMoment (m : ℕ) :=
  average (4*m) (1/4) (fun w => mirror m w * |mirror m w|)

private theorem reflectedBound (m : ℕ) :
    0 ≤ reflectedMoment m ∧ reflectedMoment m ^ 2 ≤ 12*m+1 := by
  let t := reflectedMoment m
  have h := odd_nonnegative m (fun y => y * (|y|-t)^2)
    (by intro y;rw [abs_neg,neg_mul]) (fun _ h => mul_nonneg h (sq_nonneg _))
  have he : 0 ≤ average (4*m) (1/4) (fun w => mirror m w^3) -
      2*t*reflectedMoment m + t^2*average (4*m) (1/4) (mirror m) := by
    apply h.trans_eq
    simp only [reflectedMoment,average,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_sq,sq_abs]
    ring
  rw [mirror_cube,mirror_mean] at he
  unfold t at he
  exact ⟨odd_nonnegative m (fun y => y*|y|) (by intro y;rw [abs_neg,neg_mul])
    (fun _ h => mul_nonneg h (abs_nonneg _)),by linarith only [he]⟩

private theorem compare (m w : ℕ) :
    0 ≤ mirror m w * |mirror m w| - 4*(tent m w*((w:ℝ)-m)) ∧
    mirror m w * |mirror m w| - 4*(tent m w*((w:ℝ)-m)) ≤ 4*tent m w + 1 := by
  unfold tent mirror
  rcases lt_or_ge w m with h|h
  · have he : (w:ℝ)+1 ≤ m := by exact_mod_cast show w+1 ≤ m by omega
    rw [abs_of_nonpos (by linarith : 2*((w:ℝ)-m)+1 ≤ 0),
      abs_of_nonpos (by linarith : (w:ℝ)-m ≤ 0)]
    constructor <;> linarith
  · have he : (m:ℝ) ≤ w := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*((w:ℝ)-m)+1),
      abs_of_nonneg (by linarith : 0 ≤ (w:ℝ)-m)]
    constructor <;> linarith

private theorem compare_mean (m : ℕ) :
    0 ≤ reflectedMoment m - 4*skew m ∧
      reflectedMoment m - 4*skew m ≤ 4 * average (4*m) (1/4) (tent m) + 1 := by
  unfold reflectedMoment skew
  have h (i : ℕ) (hi : i ∈ range (4*m+1)) :=
    (mass_pos quarter (Nat.le_of_lt_succ (mem_range.mp hi))).le
  have he : 4 * average (4*m) (1/4) (tent m) + 1 = 4 * average (4*m) (1/4) (tent m) +
      ∑ w ∈ range (4*m+1), mass (4*m) (1/4) w := by rw [total]
  rw [he]
  simp only [average,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  constructor
  · exact sum_nonneg fun i hi => by
      linarith only [mul_nonneg (h i hi) (compare m i).1]
  · exact sum_le_sum fun i hi => by
      linarith only [mul_le_mul_of_nonneg_left (compare m i).2 (h i hi)]

/-- The linear component has bounded squared length after normalizing
the linear mode by its true variance. -/
theorem skew_sq {m : ℕ} (hm : 0 < m) : skew m ^ 2 ≤ 2*m := by
  obtain ⟨hl,hu⟩ := compare_mean m
  obtain ⟨ha,hb⟩ := reflectedBound m
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases le_total 0 (skew m) with h|h
  · have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h)
      (sub_nonneg.mp hl) 2
    linarith only [hh,hb,hm']
  · let x := average (4*m) (1/4) (tent m)
    have hx : x^2 ≤ 3*m/4 := (mean_square quarter _ _).trans_eq (tent_sq m)
    have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (neg_nonneg.mpr h))
      (show 4*(-skew m) ≤ 4*x+1 by unfold x;linarith only [ha,hu]) 2
    linarith only [hh,hx,hm',sq_nonneg (4*x-1)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
