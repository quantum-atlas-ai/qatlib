/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Distinct two-site observables in the real QITE system

There are six active generators at two sites in Eqs. (14)–(21) of
[QImagTime19]. Their symmetrized products include each of the nine
nonidentity words of even Y parity. This is a count of different
Pauli operators, not a count of basis settings or measurement shots.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliPairs

open Matrix PauliWords PauliProducts

/-- Nonidentity, real Pauli observables on the two-site domain. -/
def targets : Finset (Word 2) := (insert 0 (active 2))ᶜ

/-- A two-site word is active if precisely one position is Y. -/
theorem active_two (w : Word 2) :
    w ∈ active 2 ↔ (w 0 = 2 ↔ w 1 ≠ 2) := by
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,
    ← neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ℤ) ≠ 1),
    ← parity, Fin.prod_univ_two, sign]
  split_ifs <;> simp_all

/-- There are six active generators and nine real nonidentity observables. -/
theorem nine : (active 2).card = 6 ∧ targets.card = 9 := by
  have hn : (0 : Word 2) ∉ active 2 := by rw [active_two]; decide
  refine ⟨small_counts.2.1,?_⟩
  rw [targets, Finset.card_compl, Finset.card_insert_of_notMem hn, small_counts.2.1]
  simp [Word]

private theorem cases_table :
    ∀ a b : Fin 4, ¬(a = 2 ↔ b ≠ 2) →
    let i : Fin 4 := if a ≠ 0 ∧ b = 0 then 0 else 2
    let j : Fin 4 := if i = 0 then 2 else
      if a = 0 ∨ a = 2 then 0 else if b = 1 then 3 else 1
    let k := letter i a
    let l := letter j b
    (i = 2 ↔ j ≠ 2) ∧ (k = 2 ↔ l ≠ 2) ∧
    letter i k = a ∧ letter j l = b ∧
      (turns i k + turns j l = 0 ∨ turns i k + turns j l = 2 ∨
        turns i k + turns j l = 4 ∨ turns i k + turns j l = 6) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

/-- Each of the nine distinct observables occurs as a signed product
of two odd-Y generators. Its coefficient is real and nonzero. -/
theorem occurs {w : Word 2} (hw : w ∈ targets) :
    ∃ u ∈ active 2, ∃ v ∈ active 2, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      op u * op v = (s : ℂ) • op w := by
  have hn : w ∉ active 2 := fun h =>
    Finset.mem_compl.mp hw (Finset.mem_insert_of_mem h)
  rw [active_two] at hn
  let i : Fin 4 := if w 0 ≠ 0 ∧ w 1 = 0 then 0 else 2
  let j : Fin 4 := if i = 0 then 2 else
    if w 0 = 0 ∨ w 0 = 2 then 0 else if w 1 = 1 then 3 else 1
  let k := letter i (w 0)
  let l := letter j (w 1)
  let u : Word 2 := ![i,j]
  let v : Word 2 := ![k,l]
  obtain ⟨hu,hv,h₀,h₁,hp⟩ := cases_table _ _ hn
  have hm : combine u v = w := by
    funext a
    fin_cases a
    · exact h₀
    · exact h₁
  refine ⟨u,(active_two _).mpr hu,v,(active_two _).mpr hv,?_⟩
  rw [word_mul, hm, angle, Fin.sum_univ_two]
  change turns i k + turns j l = 0 ∨ turns i k + turns j l = 2 ∨
    turns i k + turns j l = 4 ∨ turns i k + turns j l = 6 at hp
  change ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    Complex.I ^ (turns i k + turns j l) • op w = (s : ℂ) • op w
  rcases hp with h|h|h|h
  · exact ⟨1,Or.inl rfl,by simp [h]⟩
  · exact ⟨-1,Or.inr rfl,by simp [h]⟩
  · exact ⟨1,Or.inl rfl,by rw [h, show (4:ℕ) = 2*2 from rfl, pow_mul]; simp⟩
  · exact ⟨-1,Or.inr rfl,by rw [h, show (6:ℕ) = 2*3 from rfl, pow_mul]; norm_num⟩

end Qatlib.Papers.QImagTime19.MainResults.PauliPairs
