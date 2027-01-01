/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Tent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First and second absolute moments near the spike

The expected height differs from the total outgoing rate times the
central mass by at most the distance of the mean from the wall.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

variable {m : ℕ} {p : ℝ}

/-- Exact contribution of the single exceptional layer. -/
theorem wall_average (m : ℕ) (p u : ℝ) :
    average (4*m) p (fun w => if w=m then u else 0) = atom m p * u := by
  simp only [average,atom,mul_ite,mul_zero,sum_ite_eq',
    ite_eq_left (mem_range.mpr (show m < 4*m+1 by omega))]

/-- The averaging operator contracts the uniform bound. -/
theorem bounded (hp : p ∈ Set.Ioo (0:ℝ) 1) {n : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ w, |f w| ≤ B) : |average n p f| ≤ B := by
  unfold average
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ w ∈ range (n+1), mass n p w * B := by
      refine sum_le_sum fun w hw => ?_
      have hh := (mass_pos hp (Nat.le_of_lt_succ (mem_range.mp hw))).le
      rw [abs_mul,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hf w) hh
    _ = _ := by rw [← sum_mul,total,one_mul]

/-- The expected absolute displacement at any interior bias. -/
theorem deviation (hm : 0 < m) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    |average (4*m) p (tent m) - bend m p * atom m p| ≤ |shift m p| := by
  have he : average (4*m) p (tent m) - bend m p * atom m p =
      average (4*m) p (fun w => tent m w - generator (4*m) p (tent m) w -
        (if w=m then bend m p else 0)) := by
    rw [mul_comm (bend m p),← wall_average]
    have hn := stationary (4*m) p (tent m)
    simp only [average,mul_sub,sum_sub_distrib] at hn ⊢
    rw [hn,sub_zero]
  rw [he]
  refine bounded hp fun w => ?_
  rw [← neg_sub (generator (4*m) p (tent m) w) (tent m w),defect hm]
  split
  · simp
  · split <;> simp

/-- The second moment is binomial variance plus squared displacement. -/
theorem second (m : ℕ) (p : ℝ) :
    average (4*m) p (fun w => tent m w ^ 2) =
      variance (4*m) p + shift m p ^ 2 := by
  simp only [tent,sq_abs,centered,variance,shift,Nat.cast_mul,Nat.cast_ofNat]

/-- At resonance the variance is exactly three quarters of m. -/
theorem variance_quarter (m : ℕ) : variance (4*m) (1/4) = 3*m/4 := by
  unfold variance
  push_cast
  ring

/-- There is no displacement at the unit of comparison. -/
theorem tent_sq (m : ℕ) : average (4*m) (1/4) (fun w => tent m w ^ 2) = 3*m/4 := by
  rw [second,variance_quarter,shift]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
