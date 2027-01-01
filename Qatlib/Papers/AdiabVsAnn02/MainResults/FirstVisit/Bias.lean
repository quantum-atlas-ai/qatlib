/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Warm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Root probability bounds close to one half

If the typical root acceptance probabilities are between u^(s+2) and
u^s, a fixed interval with upper endpoint (s+2)/(2s+2) survives a root
proposal. Additive probability errors only accumulate linearly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Upper bound before adding the small tail probability. -/
def ceiling (s : ℕ) := ((s:ℝ)+2)/(2*s+2)

/-- The upper endpoint lies between one half and one. -/
theorem ceiling_bounds (s : ℕ) : ceiling s ∈ Set.Icc (1/2:ℝ) 1 := by
  have h : (0:ℝ) < 2*s+2 := by positivity
  rw [ceiling,Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

/-- The width parameter can make the endpoint as close to one half as desired. -/
theorem ceiling_close {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 1 ≤ s ∧ ceiling s < 1/2 + ε := by
  obtain ⟨s,hs⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ hε] at hs
  have hp : (0:ℝ) < s := pos_of_mul_pos_left (zero_lt_one.trans hs) hε.le
  refine ⟨s,by exact_mod_cast (show 0 < (s:ℝ) from hp),?_⟩
  rw [ceiling,div_lt_iff₀ (by positivity)]
  linarith

private theorem geom {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (s : ℕ) :
    s * u^s * (1-u) ≤ 1-u^s := by
  have hh : (s:ℝ) * u^s ≤ ∑ i ∈ range s, u^i := by
    calc
      _ = ∑ _ ∈ range s, u^s := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one hu.1 hu.2 (mem_range.mp hi).le
  exact (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu.2)).trans_eq
    (geom_sum_mul_neg _ _)

/-- The upper endpoint controls the largest possible move from
the bottom of the interval back to the on branch. -/
theorem reflect_bound {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (s : ℕ) :
    u^s * (1-(1-ceiling s)*u^(s+2)) ≤ ceiling s := by
  have hs := Nat.cast_nonneg (α := ℝ) s
  have hv := pow_nonneg hu.1 s
  have ha : u^s ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hb : u^(s+2) ≤ 1 := pow_le_one₀ hu.1 hu.2
  have he : (s:ℝ)*(u^s-u^(s+2)) ≤ 2*(1-u^s) := by
    rw [pow_add]
    linarith [geom hu s,mul_nonneg (mul_nonneg hs hv) (sq_nonneg (1-u))]
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sub_nonneg.mpr hb) ha) hs
  rw [ceiling]
  field_simp
  linarith

/-- Admissible interval for the root-on probability. The parameter u
is the uphill rate raised to the chosen block size. -/
def Inside (s : ℕ) (u e q : ℝ) :=
  (1-ceiling s) * u^(s+2) - e ≤ q ∧ q ≤ ceiling s + e

/-- The initially fair root belongs to the interval. -/
theorem inside_fair (s : ℕ) : Inside s 1 0 (1/2) := by
  have h := (ceiling_bounds s).1
  simp only [Inside,one_pow,mul_one,sub_zero,add_zero]
  exact ⟨by linarith,h⟩

variable {s : ℕ} {u v e d q r : ℝ}

/-- Reducing the temperature or enlarging the accumulated allowance
only weakens the interval condition. -/
theorem Inside.lower (h : Inside s u e q) (hv : 0 ≤ v) (hh : v ≤ u) (he : e ≤ d) :
    Inside s v d q := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hh (s+2))
    (sub_nonneg.mpr (ceiling_bounds s).2)
  exact ⟨(sub_le_sub h₁ he).trans h.1,h.2.trans (add_le_add le_rfl he)⟩

/-- A root proposal maps the interval into itself after adding one
tail allowance. There is no multiplicative loss on the previous error. -/
theorem Inside.move (h : Inside s u e q) (hu : u ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e)
    (hl : u^(s+2) * (1-q) - d ≤ r) (hr : r ≤ u^s * (1-q) + d) :
    Inside s u (e+d) r := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.2 (pow_nonneg hu.1 (s+2)),
      mul_le_of_le_one_left he (show u^(s+2) ≤ 1 from pow_le_one₀ hu.1 hu.2)]
  · linarith [reflect_bound hu s,mul_le_mul_of_nonneg_left h.1 (pow_nonneg hu.1 s),
      mul_le_of_le_one_left he (show u^s ≤ 1 from pow_le_one₀ hu.1 hu.2)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
