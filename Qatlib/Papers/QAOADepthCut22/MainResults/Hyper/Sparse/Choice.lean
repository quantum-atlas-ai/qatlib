/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Tests

@[expose] public section

/-!
# Extracting one simultaneous finite interpolation

The supplied classical probabilities refer to individual instance
pairs at separate grid points. Auxiliary geometry, small edits and a
joint realization of all tests are obtained from the explicit sample.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

/-- Separate classical probability bounds under fixed count slices of
the common and private sparse clause lists. -/
def conditional (V : Type) [Fintype V] [DecidableEq V]
    (k L m : ℕ) (a b θ : ℝ) : Prop :=
  ∀ i ≤ L, slice k (violates (V := V) a b θ L i) ((L-i)*m) (i*m) (i*m) ≤ tolerance L

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {k t p L m : ℕ} {a b θ : ℝ}

/-- All structural events and classical tests can be imposed on one
common grid of original tuples. -/
theorem choice [NeZero L] [NeZero m]
    (hn : radius k (cutoff t) p * k ≤ Fintype.card V)
    (hm : L*m * (k+1) = t^4 * Fintype.card V)
    (htyp : allowance k t p ≤ Fintype.card V * tolerance L)
    (hg : conditional V k L m a b θ) :
    ∃ z : Draw V k L m, ∀ i ≤ L,
      typical (rows (point z i)) t p ∧
      meets a b θ L i (evaluate (point z 0)) (evaluate (point z i)) := by
  refine simultaneous (fun i z => typical (rows (point z i)) t p)
    (fun i z => meets a b θ L i (evaluate (point z 0)) (evaluate (point z i))) ?_ ?_
  · intro i _
    have hcard : Fintype.card (Edge L m) * (k+1) = t^4 * Fintype.card V := by
      rwa [Fintype.card_fin]
    have h := geometry (common L m i) hn hcard
    exact le_of_mul_le_mul_left (h.trans htyp) (Nat.cast_pos.mpr Fintype.card_pos)
  · intro i hi
    exact (point_slice k m hi (violates (V := V) a b θ L i)).trans_le (hg i hi)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
