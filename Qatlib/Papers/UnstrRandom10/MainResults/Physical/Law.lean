/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Strings
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform counting on permutations of whole words

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {Ω I : Type} [Fintype Ω] {p q : Ω → Prop}

/-- A real indicator usable without a decidability assumption on the event. -/
def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0

/-- Indicator at an included outcome. -/
theorem yes {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]

/-- Indicator at an excluded outcome. -/
theorem no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]

/-- Every indicator is nonnegative. -/
theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

/-- Monotonicity of an indicator under implication. -/
theorem flag_le {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [yes hp,yes (h hp)]
  rw [no hp]
  exact flag_nn _

/-- The number of outcomes belonging to a given event. -/
def tally (p : Ω → Prop) := ∑ w, flag (p w)

/-- Uniform probability for a finite sample space. -/
def chance (p : Ω → Prop) := tally p / Fintype.card Ω

/-- Exact agreement with counting the filtered finite set. -/
theorem tally_eq (p : Ω → Prop) [DecidablePred p] :
    tally p = ((Finset.univ.filter p).card:ℝ) := by
  rw [tally,← Finset.sum_boole (R := ℝ) p Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [flag,h]

/-- The denominator in this model counts permutations of all labels. -/
theorem permutations (n : ℕ) :
    Fintype.card (Equiv.Perm (Bits n)) = Nat.factorial (2^n) := by
  rw [Fintype.card_perm,size_bits]

/-- Counting a subset via membership indicators. -/
theorem tally_mem (s : Finset Ω) : tally (fun i => i ∈ s) = s.card := by
  classical
  rw [tally_eq]
  simp

/-- A probability written explicitly as a proportion of the permutations. -/
theorem scrambled_chance {n : ℕ} (p : Equiv.Perm (Bits n) → Prop) [DecidablePred p] :
    chance p = ((Finset.univ.filter p).card:ℝ) / Nat.factorial (2^n) := by
  rw [chance,tally_eq,permutations]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
