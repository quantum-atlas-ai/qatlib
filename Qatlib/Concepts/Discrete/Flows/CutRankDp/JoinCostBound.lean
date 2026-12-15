/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.CutRankDp.UpperBoundLaw

@[expose] public section

/-!
# Pairwise join cost in a binary cut decomposition

A join pairs all entries of two child tables. The sum of these products is
bounded by `internalCount t * 2 ^ (2 * w)` under a uniform cut-rank bound
`w`. For disjoint leaves, the number of internal nodes is one less than the
number of leaves. The model counts candidate pairs before any table reduction.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix

namespace Qatlib.Concepts.CutRankDp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The size of the table at the root of a subtree.  Leaves have the
constant-size table 1; an internal node `X` has `2 ^ cut-rank(X)`. -/
noncomputable def tableSize (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecompTree V → Nat
  | .leaf _ => 1
  | .node X _ _ => 2 ^ (cutMatrix G X).rank

/-- Pairwise join work over all internal nodes: at each node multiply the
sizes of the two child tables, then recurse. -/
noncomputable def JoinCost (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecompTree V → Nat
  | .leaf _ => 0
  | .node _ l r =>
      tableSize G l * tableSize G r + JoinCost G l + JoinCost G r

/-- A subtree table has at most `2 ^ w` entries when its root cut-rank is at
most `w`. -/
theorem tableSize_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {t : DecompTree V} (h : CutRankLe G w t) :
    tableSize G t ≤ 2 ^ w := by
  cases t with
  | leaf v =>
      simp [tableSize]
      have hpos : 0 < 2 ^ w := by positivity
      omega
  | node X l r =>
      rcases h with ⟨hX, _hL, _hR⟩
      simp only [tableSize]
      exact Nat.pow_le_pow_right (by norm_num) hX

/-- **Join-cost bound.**  The total pairwise join work is at most the number
of internal nodes times `2 ^ (2 * w)`. -/
theorem joinCost_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {t : DecompTree V} (h : CutRankLe G w t) :
    JoinCost G t ≤ t.internalCount * 2 ^ (2 * w) := by
  induction t with
  | leaf v => simp [JoinCost, DecompTree.internalCount, DecompTree.internalNodes]
  | node X l r ihL ihR =>
      rcases h with ⟨hX, hL, hR⟩
      have hLsize : tableSize G l ≤ 2 ^ w := tableSize_le hL
      have hRsize : tableSize G r ≤ 2 ^ w := tableSize_le hR
      have hprod : tableSize G l * tableSize G r ≤ 2 ^ (2 * w) := by
        calc
          tableSize G l * tableSize G r ≤ 2 ^ w * 2 ^ w :=
            Nat.mul_le_mul hLsize hRsize
          _ = 2 ^ (w + w) := (Nat.pow_add 2 w w).symm
          _ = 2 ^ (2 * w) := by ring_nf
      have h1 := ihL hL
      have h2 := ihR hR
      simp only [JoinCost, DecompTree.internalCount, DecompTree.internalNodes,
        List.length_cons, List.length_append]
      calc
        tableSize G l * tableSize G r + JoinCost G l + JoinCost G r
            ≤ 2 ^ (2 * w) + l.internalCount * 2 ^ (2 * w)
                + r.internalCount * 2 ^ (2 * w) := by
                exact add_le_add (add_le_add hprod h1) h2
        _ = (l.internalNodes.length + r.internalNodes.length + 1) *
              2 ^ (2 * w) := by
            rw [DecompTree.internalCount, DecompTree.internalCount]
            ring

/-- **Leaf-count corollary.**  For a disjoint binary tree, the join cost is
at most `(number of leaves - 1) * 2 ^ (2 * w)`. -/
theorem joinCost_le_leaf {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {t : DecompTree V} (h : CutRankLe G w t)
    (hdisj : TreeDisjoint t) :
    JoinCost G t ≤ (t.leaves.card - 1) * 2 ^ (2 * w) := by
  have hcost := joinCost_le h
  have hcount := internalCount_succ_le_leafCard t hdisj
  have hle : t.internalCount ≤ t.leaves.card - 1 := by omega
  exact le_trans hcost (Nat.mul_le_mul_right (2 ^ (2 * w)) hle)

/-! ## Concrete sanity checks -/

/-- `X3` tree: two internal nodes, join cost bounded by `2 * 2^6 = 128`. -/
example : JoinCost grid3 demoTreeX3 ≤ 128 := by
  have h := joinCost_le_leaf (G := grid3) (w := 3) (t := demoTreeX3)
    demoTreeX3_cutRank demoTreeX3_disjoint
  rw [demoTreeX3_leaves] at h
  norm_num [X3] at h ⊢
  exact h

/-- `{0,1}` tree: one internal node, join cost bounded by `1 * 2^4 = 16`. -/
example : JoinCost grid3 demoTreeX1 ≤ 16 := by
  have h := joinCost_le_leaf (G := grid3) (w := 2) (t := demoTreeX1)
    demoTreeX1_cutRank (by
      refine ⟨trivial, trivial, ?_⟩
      decide)
  norm_num at h ⊢
  exact h

end Qatlib.Concepts.CutRankDp
