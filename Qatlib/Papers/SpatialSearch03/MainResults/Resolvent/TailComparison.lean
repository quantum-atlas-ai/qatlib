/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TailDecay
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A summable second-order estimate for every row correction

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

def finiteWinding (n k : ℕ) :=
  (windingWeight n k)⁻¹ * windingFactor (windingScale n k)

def limitWinding (k : ℕ) : ℝ :=
  (π*k)⁻¹ * windingFactor (π*k)

/-- Use both halves of the Fourier grid, with half weight at their
common endpoint if the side length is even. -/
def foldedWinding (n k : ℕ) :=
  if 2*k < n then finiteWinding n k else if 2*k = n then finiteWinding n k / 2 else 0

def windingBudget : ℝ := 1200 * π^3 + 480

theorem windingBudget_pos : 0 < windingBudget := by unfold windingBudget;positivity

theorem finiteWinding_eq (n k : ℕ) :
    finiteWinding n k = 4 * sliceWeight ((k:ℝ)/n) * sliceTail n ((k:ℝ)/n) / n := by
  unfold finiteWinding windingWeight windingScale windingFactor sliceWeight
    sliceTail rowWeight rowTail
  rw [mul_assoc (2:ℝ) (n:ℝ)]
  simp only [mul_inv,div_eq_mul_inv]
  ring

theorem tail_winding_bound {k : ℕ} (hk : 0 < k) :
    |limitWinding k| ≤ 120 / (k:ℝ)^5 := by
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h2 : (k:ℝ) ≤ π*k := le_mul_of_one_le_left (by positivity)
    (by linarith [Real.two_le_pi])
  have hp := h1.trans h2
  rw [limitWinding,abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr (zero_le_one.trans hp)) (windingFactor_pos hp).le)]
  exact (mul_le_of_le_one_left (windingFactor_pos hp).le (inv_le_one_of_one_le₀ hp)).trans
    (windingFactor_bound h1 h2)

theorem interior_winding_bound {k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    |finiteWinding n k - limitWinding k| ≤
      windingBudget / (n:ℝ)^2 * ((k:ℝ)^2)⁻¹ := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := winding_comparison hk hn
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht := windingProduct_change (hu.trans h1) h2 (hu.trans h3) h4 h5
  have hp : 0 < n := by omega
  refine ht.trans ?_
  refine (mul_le_mul_of_nonneg_left (windingFactor_bound hu h1) (by positivity)).trans ?_
  unfold windingBudget
  field_simp
  linarith

theorem exterior_winding_bound {k : ℕ} (hk : 0 < k) (hn : 0 < n) (h : n ≤ 2*k) :
    |limitWinding k| ≤ windingBudget / (n:ℝ)^2 * ((k:ℝ)^2)⁻¹ := by
  have he : (n:ℝ) ≤ 2*k := by exact_mod_cast h
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht : (n:ℝ)^2 ≤ 4*(k:ℝ)^3 := by
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) he 2
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (k:ℝ))]
  refine (tail_winding_bound hk).trans ?_
  have hb : 480 ≤ windingBudget := by unfold windingBudget; linarith [show 0 < π^3 by positivity]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (k:ℝ)^3 by positivity)]

theorem folded_winding_bound (hn : 0 < n) (k : ℕ) :
    |foldedWinding n k - limitWinding k| ≤
      windingBudget / (n:ℝ)^2 * ((k:ℝ)^2)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk,foldedWinding,finiteWinding,windingWeight,limitWinding]
  have hp := Nat.pos_of_ne_zero hk
  rw [foldedWinding]
  split
  · next h => exact interior_winding_bound hp h.le
  · split
    · next h =>
      obtain ⟨hl,hr⟩ := abs_le.mp (interior_winding_bound hp h.le)
      obtain ⟨hl',hr'⟩ := abs_le.mp (exterior_winding_bound hp hn h.ge)
      rw [abs_le]
      constructor <;> linarith
    · rw [zero_sub,abs_neg]
      exact exterior_winding_bound hp hn (by omega)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
