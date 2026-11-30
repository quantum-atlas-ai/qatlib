/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic

import Lean.Elab.Tactic.Omega

/-!
# Parity obstruction for the Fourier counting bound

[ArunachalamDeWolf2017], Claim 21 of the
[fixed preprint](https://arxiv.org/pdf/1607.00932v3), counts words with
a prescribed parity subset. Each symbol contributes the parity of its
multiplicity. Removing one occurrence for every odd symbol leaves an
even number of positions.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.SampleComplex16

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The number of symbols occurring an odd number of times. -/
def parityWeight (word : List I) : ℕ :=
  ∑ i : I, word.count i % 2

private theorem sum_count_eq_length (word : List I) : (∑ i : I, word.count i) = word.length := by
  induction word with
  | nil => simp
  | cons a rest ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih, eq_comm (a := a)]

/-- The length is the parity weight plus twice the number of pairs counted by multiplicity. -/
theorem length_eq_parity_weight_add_pairs (word : List I) :
    word.length = parityWeight word + 2 * ∑ i : I, word.count i / 2 := by
  rw [← sum_count_eq_length word, parityWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => (Nat.mod_add_div _ _).symm

/-- An odd excess of length above the prescribed parity weight has no words. -/
theorem parity_weight_ne_of_odd_gap (word : List I) (q : ℕ)
    (hgap : (word.length - q) % 2 = 1) : parityWeight word ≠ q := by
  intro h
  have hlen := length_eq_parity_weight_add_pairs word
  omega

end Qatlib.Papers.SampleComplex16
