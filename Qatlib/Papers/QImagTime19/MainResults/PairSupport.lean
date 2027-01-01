/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SparseFit
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-site Pauli words and row sparsity

The cost discussion on p. 2 of arXiv:1901.07653v3 uses a bound on the
number of nonidentity factors in Eq. (4). Reference [23], Theorem 1
of arXiv:1501.01715v3, uses a bound on nonzero entries per matrix row.
The sum of all distinct two-site X products separates these parameters.
This does not lower-bound the cost of simulating these commuting terms.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.QImagTime19.MainResults.PairSupport

open Matrix PauliWords SparseFit Asymptotics Filter
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {d : ℕ}

/-- All unordered pairs of distinct sites. -/
def pairs (d : ℕ) := (Finset.univ : Finset (Fin d)).powersetCard 2

/-- X at the chosen sites and the identity elsewhere. -/
def word (s : Finset (Fin d)) : Word d := fun i => if i ∈ s then 1 else 0

/-- The candidate set of Pauli words for the generator. -/
def words (d : ℕ) : Finset (Word d) := (pairs d).image word

/-- The Hermitian generator with unit coefficient on each pair. -/
def generator (d : ℕ) := term (words d) (fun _ => 1)

/-- The nonidentity letters recover the chosen sites exactly. -/
theorem support_word (s : Finset (Fin d)) : support (word s) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [support,word,hi]

/-- This family meets the two-local assumption of the tomography calculation. -/
theorem two_local (d : ℕ) : Sparse 2 (words d) := by
  intro w hw
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
  rw [support_word]
  exact (Finset.mem_powersetCard.mp hs).2.le

/-- The same expression, indexed directly by the two-site supports. -/
theorem pair_sum (d : ℕ) : generator d = ∑ s ∈ pairs d, op (word s) := by
  have hi : Function.Injective (word (d := d)) :=
    Function.LeftInverse.injective support_word
  simp [generator, term, words, Finset.sum_image hi.injOn]

/-- The generator is Hermitian in every register size. -/
theorem hermitian_generator (d : ℕ) : (generator d).IsHermitian := by
  rw [pair_sum, IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ => (PauliWords.hermitian _).eq

/-- Column label reached by flipping precisely the selected sites of a row. -/
def flip (x : Basis d) (s : Finset (Fin d)) : Basis d :=
  fun i => if i ∈ s then x i + 1 else x i

private theorem moves (x : Basis d) (s : Finset (Fin d)) (i : Fin d) :
    flip x s i ≠ x i ↔ i ∈ s := by
  by_cases hi : i ∈ s <;> simp [flip, hi]

private theorem flip_injective (x : Basis d) : Function.Injective (flip x) := by
  intro s t h
  ext i
  rw [← moves x, ← moves x, h]

private theorem letter_entry (x y : Fin 2) :
    pauliX x y = if y = x + 1 then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> norm_num [pauliX]

/-- A word contributes one at the flipped label and zero elsewhere. -/
theorem word_entry (x y : Basis d) (s : Finset (Fin d)) :
    op (word s) x y = if y = flip x s then 1 else 0 := by
  have h (i : Fin d) :
      pauliMatrix (word s i) (x i) (y i) = if y i = flip x s i then 1 else 0 := by
    by_cases hi : i ∈ s
    · simp [word, hi, pauliMatrix, letter_entry, flip]
    · simp [word, hi, pauliMatrix, Matrix.one_apply, flip, eq_comm]
  simp only [op, of_apply, h]
  by_cases hy : y = flip x s
  · simp [hy]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [ite_eq_right hy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Distinct pairs give distinct columns, with no interference. -/
theorem generator_entry (x y : Basis d) :
    generator d x y = if y ∈ (pairs d).image (flip x) then 1 else 0 := by
  rw [pair_sum, Matrix.sum_apply]
  simp only [word_entry]
  rw [← Finset.sum_image (f := fun z => if y = z then (1 : ℂ) else 0)
    (flip_injective x).injOn]
  simp

/-- The nonzero columns in the indicated row of the actual Pauli sum. -/
def columns (x : Basis d) : Finset (Basis d) :=
  Finset.univ.filter fun y => generator d x y ≠ 0

/-- Every row has exactly one nonzero entry per unordered pair. -/
theorem row_count (x : Basis d) : (columns x).card = d.choose 2 := by
  have h : columns x = (pairs d).image (flip x) := by
    ext y
    simp [columns, generator_entry]
  rw [h, Finset.card_image_of_injective _ (flip_injective x), pairs, Finset.card_powersetCard]
  simp

/-- Above an explicit threshold every row exceeds the proposed linear bound. -/
theorem exceeds (c : ℕ) (hd : 2 * c + 2 ≤ d) (x : Basis d) :
    c * d < (columns x).card := by
  rw [row_count, Nat.choose_two_right]
  have hm := Nat.mul_le_mul_left d (show 2 * c + 1 ≤ d - 1 by omega)
  rw [show d * (2 * c + 1) = 2 * (c * d) + d by ring] at hm
  omega

/-- The row bound is not linear for any choice of a row at each size. -/
theorem not_linear (x : ∀ d, Basis d) :
    ¬ (fun d => ((columns (x d)).card : ℝ)) =O[atTop] (fun d => (d : ℝ)) := by
  intro h
  obtain ⟨c,hc⟩ := isBigO_iff.mp h
  obtain ⟨k,hk⟩ := exists_nat_gt c
  obtain ⟨d,hg,hd⟩ := (hc.and (eventually_ge_atTop (2 * k + 2))).exists
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hg
  have he : (k : ℝ) * d < (columns (x d)).card := by exact_mod_cast exceeds k hd (x d)
  exact he.not_ge (hg.trans (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)))

end Qatlib.Papers.QImagTime19.MainResults.PairSupport
