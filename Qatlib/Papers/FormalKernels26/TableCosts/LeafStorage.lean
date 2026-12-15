/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Discrete.Flows.CutRankDp.UpperBoundLaw

/-!
# Leaf storage in a binary cut decomposition

The finite graph kernels distinguish the cut-signature entries at internal nodes
from the constant-size tables stored at leaves. Disjoint leaf labels let us
count the internal nodes exactly and bound the combined table storage for
nonuniform leaf capacities.
-/

public section

namespace Qatlib.Papers.FormalKernels26

open Qatlib.Concepts.CutRankDp

/-- In a full binary cut tree with disjoint sibling labels, the number of
distinct leaf labels exceeds the internal-node count by exactly one. -/
theorem leaf_count_eq {V : Type*} [DecidableEq V] (tree : DecompTree V)
    (hd : TreeDisjoint tree) : tree.leaves.card = tree.internalCount + 1 := by
  induction tree with
  | leaf v => simp [DecompTree.leaves, DecompTree.internalCount, DecompTree.internalNodes]
  | node cut l r hl hr =>
    obtain ⟨hdl, hdr, hdis⟩ := hd
    rw [DecompTree.leaves, Finset.card_union_of_disjoint hdis, hl hdl, hr hdr]
    simp [DecompTree.internalCount, DecompTree.internalNodes]
    omega

/-- Given width w and at most B entries at each leaf, bound the sum of all
leaf allocations and internal signature tables by their separate budgets. -/
theorem storage_with_leaf_tables {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (tree : DecompTree V) {w b : ℕ}
    (hd : TreeDisjoint tree) (hw : CutRankLe G w tree) (entries : V → ℕ)
    (hcap : ∀ v ∈ tree.leaves, entries v ≤ b) :
    tree.tableEntries G + ∑ v ∈ tree.leaves, entries v ≤
      (tree.leaves.card - 1) * 2 ^ w + tree.leaves.card * b := by
  have hleaf : (∑ v ∈ tree.leaves, entries v) ≤ tree.leaves.card * b := by
    simpa using Finset.sum_le_sum hcap
  have count : tree.leaves.card - 1 = tree.internalCount := by rw [leaf_count_eq tree hd]; omega
  rw [count]
  exact add_le_add (tableEntries_le hw) hleaf

end Qatlib.Papers.FormalKernels26
