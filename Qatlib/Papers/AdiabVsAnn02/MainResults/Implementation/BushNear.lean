/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial weight comparisons on a four-bond neighborhood

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- The symmetric band of width four. -/
def Close (i j : ℕ) : Prop := i ≤ j+4 ∧ j ≤ i+4

/-- On this band positive occupations are comparable. -/
theorem Close.ratio (h : Close i j) : mark i ≤ 5*mark j := by
  have hh : (i:ℝ) ≤ j+4 := by exact_mod_cast h.1
  rw [mark,mark]
  linarith only [hh,Nat.cast_nonneg (α := ℝ) j]

/-- The occupation weights have a uniformly bounded additive change. -/
theorem Close.distance (h : Close i j) : |mark i-mark j| ≤ 4 := by
  have hh : (i:ℝ) ≤ j+4 := by exact_mod_cast h.1
  have ht : (j:ℝ) ≤ i+4 := by exact_mod_cast h.2
  rw [mark,mark]
  exact abs_le.mpr ⟨by linarith only [ht],by linarith only [hh]⟩

/-- Differencing a fixed power absorbs one factor of occupation. -/
theorem mark_change (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, Close i j →
      mark i*|mark i^k-mark j^k| ≤ C*mark i^k := by
  induction k with
  | zero => exact ⟨1,zero_lt_one,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨5*C+4,by positivity,fun i j hij => ?_⟩
    have hi := mark_pos i
    have hj := mark_pos j
    have ht : mark i^(k+1)-mark j^(k+1) =
        mark j*(mark i^k-mark j^k)+(mark i-mark j)*mark i^k := by ring
    rw [ht]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hi.le).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hj,abs_of_pos (pow_pos hi k)]
    have hr := (show Close j i from ⟨hij.2,hij.1⟩).ratio
    rw [pow_succ]
    linarith only [mul_le_mul hr (h i j hij) (by positivity) (by positivity),
      mul_le_mul_of_nonneg_right hij.distance (mul_nonneg (pow_pos hi k).le hi.le)]

/-- The squared difference absorbs two powers while splitting the two
remaining weights evenly between the endpoints. -/
theorem mark_square (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, Close i j →
      mark i^2*(mark i^k-mark j^k)^2 ≤ C*mark i^k*mark j^k := by
  obtain ⟨C,hC,h⟩ := mark_change k
  refine ⟨5*C^2,by positivity,fun i j hij => ?_⟩
  have hi := mark_pos i
  have hj := mark_pos j
  have ht := h j i ⟨hij.2,hij.1⟩
  rw [abs_sub_comm] at ht
  have hu : mark i*|mark i^k-mark j^k| ≤ 5*C*mark j^k := by
    linarith only [mul_le_mul_of_nonneg_right hij.ratio (abs_nonneg (mark i^k-mark j^k)),ht]
  have hv := mul_le_mul (h i j hij) hu (by positivity) (by positivity)
  rw [← sq,mul_pow,sq_abs] at hv
  linarith only [hv]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
