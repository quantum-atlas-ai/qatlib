/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushDoubleChange
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAdjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summable bounds for the occupation commutator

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

private theorem pair_change {C : ℝ} (f : ℕ → ℝ)
    (h : mark i^2*(mark i^k-mark j^k)^2 ≤ C*mark i^k*mark j^k) :
    |f i| * (175*mark i^2*|twice k i f j|) ≤ 175*C*(|raised k f i| * |raised k f j|) := by
  rw [twice,raised,raised,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (mark i^k-mark j^k)),
    abs_of_pos (pow_pos (mark_pos i) k),abs_of_pos (pow_pos (mark_pos j) k)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg (f i)) (abs_nonneg (f j)))]

private theorem row_change {C : ℝ} (ha : Band a) (hf : Short (n+1) f)
    (h : ∀ j, Close i j → mark i^2*(mark i^k-mark j^k)^2 ≤ C*mark i^k*mark j^k) :
    |f i*remainder n a (twice k i f) i| ≤
      175*C*(∑ j ∈ around n i, |raised k f i| * |raised k f j|) := by
  have hh (j : ℕ) (h₁ : i ≤ j+4) (h₂ : j ≤ i+4) :
      |twice k i f j| ≤ ∑ l ∈ around n i, |twice k i f l| := by
    by_cases hj : j ≤ n
    · exact single_le_sum (f := fun l => |twice k i f l|) (fun _ _ => abs_nonneg _)
        (in_around.mpr ⟨hj,h₁,h₂⟩)
    simp only [twice,hf j (by omega),mul_zero,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (remainder_local ha n i _ hh) (abs_nonneg _)).trans ?_
  simp only [mul_sum]
  exact sum_le_sum fun j hj => pair_change f (h j (in_around.mp hj).2)

/-- A size-independent constant controls the commutator after both powers
of the occupation coefficient have been absorbed into differences. -/
theorem commute (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n a (f : ℕ → ℝ), Band a → Short (n+1) f →
    |dot n (raised k f) (act n a (raised k f))-dot n (raised k (raised k f)) (act n a f)| ≤
      C*mass₁ n (raised k f) := by
  obtain ⟨C,hC,h⟩ := mark_square k
  refine ⟨175*C*9/2,by positivity,fun n a f ha hf => ?_⟩
  have hs := sum_le_sum (s := range (n+1)) fun i _ => row_change ha hf (h i)
  rw [← mul_sum] at hs
  have ht := (abs_sum_le_sum_abs _ _).trans (hs.trans
    (mul_le_mul_of_nonneg_left (around_products n (raised k f)) (by positivity)))
  rw [double_change,abs_mul,abs_of_pos zero_lt_two,abs_sub_comm] at ht
  linarith only [ht]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
