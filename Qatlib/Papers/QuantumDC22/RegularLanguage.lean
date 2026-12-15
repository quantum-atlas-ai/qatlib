/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Cost.RecursionCost.LevelBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Divide and conquer for `20*2` recognition

[ChildsEtAl2022QuantumDivide], Section 3.1. The language predicate
splits into two local searches and a crossing search. The exact
recurrence bound takes the adversary composition inequality and local
search cost as premises. The Appendix A.2 failure bound takes the
one-step contraction and the Markov bound as premises.
-/

@[expose] public section

namespace Qatlib.Papers.QuantumDC22.RegularLanguage

open Qatlib.Concepts.RecursionCost.LevelBounds

/-- A substring with two `2` endpoints and all-zero interior. -/
def HasPatternBetween {n : Nat} (word : Fin n → Fin 3) (i j : Fin n) : Prop :=
  i.val < j.val ∧ word i = 2 ∧ word j = 2 ∧
    ∀ k : Fin n, i.val < k.val → k.val < j.val → word k = 0

/-- The regular language `Σ*20*2Σ*` on words of length `n`. -/
def RecognizesPattern {n : Nat} (word : Fin n → Fin 3) : Prop :=
  ∃ i j, HasPatternBetween word i j

/-- Recognition splits into a left, right, or crossing occurrence, as in
Equation (18). A cut is the first position on the right. -/
theorem recognizes_iff_split {n : Nat} (word : Fin n → Fin 3) (cut : Nat) :
    RecognizesPattern word ↔
      (∃ i j, HasPatternBetween word i j ∧ j.val < cut) ∨
      (∃ i j, HasPatternBetween word i j ∧ cut ≤ i.val) ∨
      (∃ i j, HasPatternBetween word i j ∧ i.val < cut ∧ cut ≤ j.val) := by
  constructor
  · rintro ⟨i, j, found⟩
    by_cases left : j.val < cut
    · exact Or.inl ⟨i, j, found, left⟩
    by_cases right : cut ≤ i.val
    · exact Or.inr (Or.inl ⟨i, j, found, right⟩)
    · exact Or.inr (Or.inr ⟨i, j, found, by omega, by omega⟩)
  · rintro (⟨i, j, found, _⟩ | ⟨i, j, found, _⟩ | ⟨i, j, found, _, _⟩)
    all_goals exact ⟨i, j, found⟩

/-- Any crossing occurrence uses the nearest `2` on either side of the cut.
The nearest indices are supplied by the crossing-search interface. -/
theorem crossing_iff_nearest {n cut : Nat} (word : Fin n → Fin 3)
    (left right : Fin n) (onLeft : left.val < cut) (onRight : cut ≤ right.val)
    (leftTwo : word left = 2) (rightTwo : word right = 2)
    (lastOnLeft : ∀ k : Fin n, k.val < cut → word k = 2 → k.val ≤ left.val)
    (firstOnRight : ∀ k : Fin n, cut ≤ k.val → word k = 2 → right.val ≤ k.val) :
    (∃ i j, HasPatternBetween word i j ∧ i.val < cut ∧ cut ≤ j.val) ↔
      HasPatternBetween word left right := by
  constructor
  · rintro ⟨i, j, found, iLeft, jRight⟩
    have ile := lastOnLeft i iLeft found.2.1
    have rle := firstOnRight j jRight found.2.2.1
    have ie : i = left := by
      apply Fin.ext
      by_contra difference
      have zero := found.2.2.2 left (by omega) (by omega)
      rw [leftTwo] at zero
      exact (by decide : (2 : Fin 3) ≠ 0) zero
    have je : j = right := by
      apply Fin.ext
      by_contra difference
      have zero := found.2.2.2 right (by omega) (by omega)
      rw [rightTwo] at zero
      exact (by decide : (2 : Fin 3) ≠ 0) zero
    simpa [ie, je] using found
  · intro found
    exact ⟨left, right, found, onLeft, onRight⟩

/-- Length-one words always give a negative recognition result. -/
theorem no_pattern_length_one (word : Fin 1 → Fin 3) : ¬ RecognizesPattern word := by
  rintro ⟨i, j, ordered, _, _, _⟩
  have := i.isLt
  have := j.isLt
  omega

/-- On inputs of length `2^r`, squared adversary composition for two
recursive calls and a linear squared auxiliary budget yields the
Section 3.1 bound. The constant-function base adversary cost is zero. -/
theorem recognition_adversary_le (adversary : Nat → ℝ) {cost : ℝ}
    (base : adversary 0 = 0)
    (step : ∀ r, adversary (r + 1) ^ 2 ≤ 2 * adversary r ^ 2 + cost * 2 ^ (r + 1))
    (r : Nat) :
    adversary r ≤ Real.sqrt (2 ^ r * (cost * r)) := by
  have squared := critical_level_le (fun r => adversary r ^ 2)
    (branching := 2) (base := 0) (localCost := cost) (by norm_num)
    (by simp [base]) step r
  have h : adversary r ^ 2 ≤ 2 ^ r * (cost * r) := by simpa using squared
  exact Real.le_sqrt_of_sq_le h

/-- The Appendix A.2 error budget. Contraction of the expected candidate
count and an upper bound on failure from that count yield error at most
`δ` once the geometric upper bound falls below `δ`. -/
theorem randomized_search_error_le (expected failure : Nat → ℝ) {size δ : ℝ}
    (initial : expected 0 ≤ size)
    (contracts : ∀ r, expected (r + 1) ≤ (3 / 4 : ℝ) * expected r)
    (markov : ∀ r, failure r ≤ expected r)
    (r : Nat) (budget : (3 / 4 : ℝ) ^ r * size ≤ δ) :
    failure r ≤ δ :=
  (markov r).trans ((contracting_level_le expected (by norm_num) initial contracts r).trans budget)

end Qatlib.Papers.QuantumDC22.RegularLanguage
