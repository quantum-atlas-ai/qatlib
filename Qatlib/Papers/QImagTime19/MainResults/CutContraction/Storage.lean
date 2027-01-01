/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Input
public import Qatlib.Papers.QImagTime19.MainResults.Resource.KnownCost

@[expose] public section

/-!
# Space for the input and contraction tables

For the local computation discussed on p. 2 of arXiv:1901.07653v3
we retain even the consumed message rows of one contraction in the
count. Independent words may reuse this storage. The count is in
scalar table entries and excludes bit representations and indexing.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter LatticeSupport LocalSolver
open LatticeEvolution (index)
open scoped Matrix.Norms.L2Operator

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

open Resource.DenseElimination Resource.PauliTable
open LayerColoring (Incidence)

open FinalSupport

/-- Number of entries in every message row taken together. -/
def cells (S : Fin L → Finset (Fin N)) : ℕ :=
  ∑ t ∈ range (N+1), Fintype.card (Key (Labels S) (frontier S t))

/-- A contraction stores at most a linear number of scalar entries at
fixed width and load, even when all preceding rows are retained. -/
theorem cells_le (hw : Width S w) (hr : Incidence S r) (hL : L ≤ n*m) :
    cells (schedule S L) ≤ (N+1) * (4^(n*r+1))^w := by
  unfold cells
  refine (sum_le_sum fun t ht => key_card
    (show 1 ≤ (4:ℕ)^(n*r+1) from Nat.one_le_pow _ _ (by decide)) (labels_le (schedule_load hr hL))
      (schedule_width hw L t (Nat.le_of_lt_succ (mem_range.mp ht)))).trans_eq ?_
  simp

/-- Scalar slots for product input, local Hamiltonian and filter tables,
message rows of one contraction, all singleton tables and selections,
and one joint table on E. -/
def slots (S : Fin m → Finset (Fin N)) (L : ℕ) (E : Finset (Fin N)) : ℕ :=
  2*N + 2*blockEntries S + cells (schedule S L) + 5*N + Fintype.card (Label E)

/-- The stored arrays in the serial moment algorithm have a linear bound
for fixed term size, incidence, sweep count, width and joint output cap. -/
theorem slots_linear {k b : ℕ} (hne : ∀ j, (S j).Nonempty)
    (hk : ∀ j, (S j).card ≤ k) (hw : Width S w) (hr : Incidence S r)
    (hL : L ≤ n*m) {E : Finset (Fin N)} (hb : E.card ≤ b) :
    slots S L E ≤ (N+1) * (7 + 2*r*4^k + (4^(n*r+1))^w + 4^b) := by
  have hm := Resource.KnownCost.term_count hne hr
  have hi := (input_size hk).trans (Nat.mul_le_mul_right _ hm)
  have hs := cells_le hw hr hL
  have he : Fintype.card (Label E) ≤ 4^b := by
    rw [entries]
    exact Nat.pow_le_pow_right (by decide) hb
  unfold slots
  have hu := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl (2*N))
      (Nat.mul_le_mul_left 2 hi)) hs) (Nat.le_refl (5*N))) he
  refine hu.trans ?_
  ring_nf
  omega

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
