/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.EightScores
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.BlockHistogram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinguishing every line by a short linear combination of its counts

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- Four histogram entries suffice to separate this specific set of
24 lines. No injectivity on arbitrary histograms is needed. -/
def weight (h : ℕ → ℕ) : ℕ := 7*h 0 + 9*h 1 + 6*h 2 + 4*h 5

/-- Expected values, listed by rows, columns and symbols. -/
def keys : Fin 3 → Fin 8 → ℕ :=
  ![![38,39,31,66,44,36,61,46],
    ![54,30,40,57,52,51,34,43],
    ![53,41,45,33,18,50,58,63]]

/-- Recompute the 24 values from the verified score grid. -/
theorem key_check : ∀ i a, weight (freq8 seed grid i a) = keys i a := by decide

/-- The actual values are pairwise distinct. -/
theorem keys_unique : ∀ i a j b, keys i a = keys j b → i = j ∧ a = b := by decide

/-- Bridge from graph-invariant counts to the numerical certificate. -/
theorem seed_weight (i : Fin 3) (a : Fin 8) :
    weight (hist (board seed) i a) = keys i a := by
  rw [show hist (board seed) i a = freq8 seed grid i a from
    funext (checked_freq seed_test i a)]
  exact key_check i a

/-- All line histograms of the seed are different. -/
theorem seed_separates : Separates (board seed) := by
  intro i a j b h
  apply keys_unique
  rw [← seed_weight,← seed_weight,h]

/-- An explicit Latin square of order 8(2t+1). -/
def exampleBoard (t : ℕ) := expand t (board seed) (board binary)

/-- Line separation at every order in this sequence. -/
theorem example_separates (t : ℕ) : Separates (exampleBoard t) := by
  apply expanded_separates t seed_separates (by decide : 0 < 8) seed_zero
  · intro i a
    rw [binary_hist]
    rfl
  · intro i a j b
    funext d
    rw [binary_hist,binary_hist]

/-- Every graph automorphism of any square in the sequence is trivial. -/
theorem example_rigid (t : ℕ) : Rigid (exampleBoard t) := by
  apply rigid_of_separates _ (example_separates t)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
