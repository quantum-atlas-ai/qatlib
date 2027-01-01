/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform overlap estimate for the comparison tent

The coarse gap estimate first controls the norm at the exceptional
weight. Completing one more square then bounds the overlap error by
a term of order √m compared with a principal term of order m.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset Real

namespace Overlap

variable {m : ℕ} {f : ℕ → ℝ} {z : ℝ}

private theorem norm_bound (f : ℕ → ℝ) (m : ℕ) :
    pairing m f f ≤ 2 * pairing m (error m f) (error m f) + 2*f m^2*(3*m/4) := by
  rw [← tent_sq]
  simp only [pairing,average,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have hp := (mass_pos quarter (Nat.le_of_lt_succ (mem_range.mp hw))).le
  unfold error
  linarith only [mul_nonneg hp (sq_nonneg (f w-2*f m*tent m w))]

private theorem estimate {a b t r : ℝ} (hr : 1600 ≤ r) (hz : r*z^2 ≤ 400)
    (hb : b ≤ z^2 + 3*t^2) (ha : a ≤ 2*b + 2*t^2*(3*r/4)) (hu : a = 1) :
    0 < t^2 ∧ b ≤ 1603*t^2 := by
  have hp : 0 < r := by linarith only [hr]
  have h₁ : z^2 ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hr,hz]
  have h₂ : 1 ≤ 4*r*t^2 := by
    linarith only [ha,hu,hb,h₁,mul_le_mul_of_nonneg_right hr (sq_nonneg t),sq_nonneg t]
  have h₃ : z^2 ≤ 1600*t^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hz,h₂]
  constructor
  · exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h₂) (by positivity)
  · linarith only [h₃,hb]

/-- The residual energy is bounded by a constant times the squared
value at the wall. That value is nonzero. -/
theorem controlled (hm : 1600 ≤ m) (h : Equation m z f) (hz : 0 < z)
    (hu : (m:ℝ)*z^2 ≤ 400) (hf : pairing m f f = 1) :
    0 < f m ^ 2 ∧ pairing m (error m f) (error m f) ≤ 1603*f m^2 :=
  estimate (by exact_mod_cast hm) hu (error_bound (by omega) h hz hf) (norm_bound f m) hf

private theorem test (m : ℕ) (f : ℕ → ℝ) :
    0 ≤ (m:ℝ) * pairing m (error m f) (error m f) +
      80*√(m:ℝ)*f m*(pairing m f (tent m) - f m*(3*m/4)) +
      1600*f m^2*(3*m/4) := by
  rw [← tent_sq]
  simp only [pairing,average,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_nonneg fun i hi => ?_
  have hp := (mass_pos quarter (Nat.le_of_lt_succ (mem_range.mp hi))).le
  have hx := mul_nonneg hp (sq_nonneg (√(m:ℝ)*error m f i + 40*f m*tent m i))
  rw [add_sq,mul_pow (√(m:ℝ)),Real.sq_sqrt (Nat.cast_nonneg _)] at hx
  unfold error at *
  linarith only [hx]

/-- A lower bound for the signed overlap, with no arbitrary choice
of the sign of the ground vector. -/
theorem lower (hm : 0 < m)
    (h : pairing m (error m f) (error m f) ≤ 1603*f m^2) :
    f m ^ 2 * (3*m/4 - 36*√(m:ℝ)) ≤ f m * pairing m f (tent m) := by
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  apply le_of_mul_le_mul_left _ (show 0 < 80*√(m:ℝ) by positivity)
  linarith only [test m f,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m),
    congrArg (fun x : ℝ => x*f m^2) hr,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (f m))]

end Overlap

/-- A finite upper bound for the scaled gap with sharp leading coefficient. -/
theorem resonance_bound {m : ℕ} (hm : 1600 ≤ m) {d : ℝ} (hd : 0 < d) :
    deficit m d * (3*m/4 - 36*√(m:ℝ)) ≤ atom m (1/4) * (3*m/2) := by
  have hp : 0 < m := by omega
  obtain ⟨f,hf,he⟩ := equation hp hd
  have hh : pairing m f f = 1 := by simpa only [pairing,sq] using hf
  obtain ⟨hz,hu⟩ := small (show 1024 ≤ m by omega) hd
  obtain ⟨ht,hb⟩ := Overlap.controlled hm he hz hu hh
  have hlo := mul_le_mul_of_nonneg_left (Overlap.lower hp hb) hz.le
  have hkey := congrArg (fun x : ℝ => x*f m) (tent_moment hp he)
  apply le_of_mul_le_mul_left _ ht
  linarith only [hlo,hkey]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
