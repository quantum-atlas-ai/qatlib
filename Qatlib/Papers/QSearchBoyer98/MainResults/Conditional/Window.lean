/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Scale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact normalized stage costs and the capped recurrence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

/-- Number of integers in the real sampling window. -/
def size (p : Parameters) (x : ℝ) := ⌈x/scale p⌉₊

/-- Rounded width in units of the critical width. -/
def rounded (p : Parameters) (x : ℝ) := (size p x:ℝ) * scale p

/-- Angle subtended by the integer window. -/
def arc (p : Parameters) (x : ℝ) := (size p x:ℝ) * p.angle

/-- Conditional probability of needing another attempt. -/
def miss (p : Parameters) (x : ℝ) :=
  1/2 + sin (2*arc p x) / (4*rounded p x)

/-- Normalized mean iteration charge, whether the attempt wins or loses. -/
def fee (p : Parameters) (x : ℝ) := (rounded p x - scale p)/2

/-- Capped real width after one more failure. -/
def advance (p : Parameters) (x : ℝ) := min (6/5*x) p.cap

/-- Expected future iteration charge, counting at most n attempts.
A charge is paid every time the window is reached. -/
def future (p : Parameters) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => fee p x + miss p x * future p (advance p x) n

theorem bounds (p : Parameters) (hx : 0 < x) :
    x ≤ rounded p x ∧ rounded p x < x + scale p := by
  have hs := scale_pos p
  have hb := Nat.ceil_lt_add_one (div_pos hx hs).le
  refine ⟨(div_le_iff₀ hs).mp (Nat.le_ceil _),?_⟩
  have h := mul_lt_mul_of_pos_right hb hs
  rw [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at h
  exact h

theorem arc_bounds (p : Parameters) (hx : 0 < x) :
    x ≤ arc p x ∧ rounded p x ≤ arc p x := by
  have hl : rounded p x ≤ arc p x :=
    mul_le_mul_of_nonneg_left (Real.sin_le p.pos.le) (by positivity)
  exact ⟨(bounds p hx).1.trans hl,hl⟩

theorem arc_error (hs : scale p ≤ 0.41) (x : ℝ) :
    arc p x ≤ rounded p x + 0.2 * rounded p x * scale p^2 ∧
    arc p x ≤ 1.034 * rounded p x := by
  obtain ⟨hl,hu⟩ := angle_bound hs
  have hn : 0 ≤ (size p x:ℝ) := by positivity
  unfold arc rounded
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hn,
    mul_le_mul_of_nonneg_left (hl.trans hu) hn]

theorem charge (p : Parameters) (hx : 0 < x) : fee p x ≤ x/2 := by
  unfold fee
  linarith only [(bounds p hx).2]

/-- Uniform envelope from the sine quotient, allowing any cap. -/
theorem chance (p : Parameters) (hx : 1 ≤ x) :
    0 ≤ miss p x ∧ miss p x ≤ 1 ∧ 4*x*miss p x ≤ 2*x+1 := by
  have hp : 0 < x := by linarith
  have hy := (bounds p hp).1
  have hh : 0 < 4*rounded p x := by linarith
  have he : -1 ≤ (miss p x-1/2)*(4*rounded p x) ∧
      (miss p x-1/2)*(4*rounded p x) ≤ 1 := by
    rw [miss,add_sub_cancel_left,div_mul_cancel₀ _ hh.ne']
    exact ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hz : 0 ≤ miss p x := by
    by_contra! hl
    nlinarith only [hx,hy,he.1,mul_neg_of_neg_of_pos hl hh]
  have hu : miss p x ≤ 1 := by
    by_contra! hl
    linarith only [hx,hy,he.2,mul_lt_mul_of_pos_right hl hh]
  refine ⟨hz,hu,?_⟩
  rcases le_total (miss p x) (1/2) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h hp.le]
  linarith only [he.2,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

/-- The simple induction is also the boundary condition used after the
finite trigonometric estimates. -/
theorem coarse (p : Parameters) (hx : 1 ≤ x) (n : ℕ) :
    future p x n ≤ 5/4*x+3/2 := by
  induction n generalizing x with
  | zero => rw [future]; linarith
  | succ n ih =>
    have ht : 1 ≤ advance p x := le_min (by linarith) p.capped
    have hu : advance p x ≤ 6/5*x := min_le_left _ _
    obtain ⟨h₁,h₂,h₃⟩ := chance p hx
    have hh := Critical.step (show 0 < x by linarith)
      (show min (6/5*x) 1 ≤ advance p x from min_le_min le_rfl p.capped) hu h₁ h₂ h₃
    have he (z : ℝ) (hz : 1 ≤ z) : Critical.reserve z = 5/4*z+3/2 := by
      unfold Critical.reserve
      split_ifs <;> linarith
    rw [he _ ht,he _ hx] at hh
    rw [future]
    exact (add_le_add (charge p (by linarith : 0 < x))
      (mul_le_mul_of_nonneg_left (ih ht) h₁)).trans hh

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
