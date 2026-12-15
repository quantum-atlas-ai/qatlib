/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.CutRankDp.SignatureBound
public import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Table size of a binary cut decomposition

Each internal node is labelled by a vertex cut. If the cut ranks are bounded
by `w`, each internal table has at most `2 ^ w` entries. With disjoint
leaves contained in `A`, the sum of the internal table sizes is at most
`A.card * 2 ^ w`. The table count treats leaves separately.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix

namespace Qatlib.Concepts.CutRankDp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A binary A-side decomposition tree.  Leaves are vertices; every
`node X l r` is an internal table node with cut subset `X`. -/
inductive DecompTree (V : Type*) where
  | leaf : V → DecompTree V
  | node : Finset V → DecompTree V → DecompTree V → DecompTree V

/-- Leaves of the decomposition tree, as a finite set. -/
def DecompTree.leaves : DecompTree V → Finset V
  | .leaf v => {v}
  | .node _ l r => l.leaves ∪ r.leaves

/-- Internal table nodes, in deterministic preorder. -/
def DecompTree.internalNodes : DecompTree V → List (Finset V)
  | .leaf _ => []
  | .node X l r => X :: (l.internalNodes ++ r.internalNodes)

/-- Number of internal table nodes. -/
def DecompTree.internalCount (t : DecompTree V) : Nat :=
  t.internalNodes.length

/-- Total table entries at internal nodes, using the exact cut-rank
exponent at each node. -/
noncomputable def DecompTree.tableEntries (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecompTree V → Nat
  | .leaf _ => 0
  | .node X l r =>
      2 ^ (cutMatrix G X).rank + l.tableEntries G + r.tableEntries G

/-- Every internal node has cut-rank at most `w`. -/
def CutRankLe (G : SimpleGraph V) [DecidableRel G.Adj] (w : Nat) :
    DecompTree V → Prop
  | .leaf _ => True
  | .node X l r =>
      (cutMatrix G X).rank ≤ w ∧ CutRankLe G w l ∧ CutRankLe G w r

/-- Sibling leaf sets are disjoint, so the internal-node count can be
charged to the leaves. -/
def TreeDisjoint : DecompTree V → Prop
  | .leaf _ => True
  | .node _ l r =>
      TreeDisjoint l ∧ TreeDisjoint r ∧ Disjoint l.leaves r.leaves

/-- Every internal node listed by the tree has cut-rank at most `w`. -/
theorem cutRank_le_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {t : DecompTree V} (h : CutRankLe G w t)
    {X : Finset V} (hX : X ∈ t.internalNodes) :
    (cutMatrix G X).rank ≤ w := by
  induction t with
  | leaf v => simp [DecompTree.internalNodes] at hX
  | node Xn l r ihL ihR =>
      rcases h with ⟨hXn, hL, hR⟩
      simp only [DecompTree.internalNodes, List.mem_cons, List.mem_append] at hX
      rcases hX with hX | hX | hX
      · subst X
        exact hXn
      · exact ihL hL hX
      · exact ihR hR hX

/-- A node table has at most `2 ^ w` entries when its cut rank is at most
`w`.  This is the node-level L2 statement. -/
theorem node_table_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {t : DecompTree V} (h : CutRankLe G w t)
    {X : Finset V} (hX : X ∈ t.internalNodes) :
    Nat.card (LinearMap.range (signatureMap G X)) ≤ 2 ^ w := by
  have hr := cutRank_le_of_mem h hX
  calc
    Nat.card (LinearMap.range (signatureMap G X))
        ≤ 2 ^ (cutMatrix G X).rank := signature_card_le G X
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hr

/-- Sum of internal-node table entries is at most the node count times
`2 ^ w`. -/
theorem tableEntries_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {t : DecompTree V} (h : CutRankLe G w t) :
    t.tableEntries G ≤ t.internalCount * 2 ^ w := by
  induction t with
  | leaf v => simp [DecompTree.tableEntries, DecompTree.internalCount,
      DecompTree.internalNodes]
  | node X l r ihL ihR =>
      rcases h with ⟨hX, hL, hR⟩
      have hx : 2 ^ (cutMatrix G X).rank ≤ 2 ^ w :=
        Nat.pow_le_pow_right (by norm_num) hX
      have h1 := ihL hL
      have h2 := ihR hR
      simp only [DecompTree.tableEntries, DecompTree.internalCount,
        DecompTree.internalNodes, List.length_cons, List.length_append]
      calc
        2 ^ (cutMatrix G X).rank + l.tableEntries G + r.tableEntries G
            ≤ 2 ^ w + l.internalCount * 2 ^ w + r.internalCount * 2 ^ w := by
                exact add_le_add (add_le_add hx h1) h2
        _ = (l.internalNodes.length + r.internalNodes.length + 1) * 2 ^ w := by
            rw [DecompTree.internalCount, DecompTree.internalCount]
            ring

omit [Fintype V] in
/-- A binary tree with disjoint leaves has at most one internal node per
leaf, with one unit of slack. -/
theorem internalCount_succ_le_leafCard (t : DecompTree V)
    (h : TreeDisjoint t) :
    t.internalCount + 1 ≤ t.leaves.card := by
  induction t with
  | leaf v => simp [DecompTree.internalCount, DecompTree.internalNodes,
      DecompTree.leaves]
  | node X l r ihL ihR =>
      rcases h with ⟨hL, hR, hdisj⟩
      have h1 := ihL hL
      have h2 := ihR hR
      have h1' : l.internalNodes.length + 1 ≤ l.leaves.card := by
        simpa [DecompTree.internalCount] using h1
      have h2' : r.internalNodes.length + 1 ≤ r.leaves.card := by
        simpa [DecompTree.internalCount] using h2
      have hcard : (DecompTree.node X l r).leaves.card =
          l.leaves.card + r.leaves.card := by
        simp [DecompTree.leaves, Finset.card_union_of_disjoint hdisj]
      calc
        (DecompTree.node X l r).internalCount + 1
            = 1 + l.internalNodes.length + r.internalNodes.length + 1 := by
                simp [DecompTree.internalCount, DecompTree.internalNodes]
                omega
        _ ≤ l.leaves.card + r.leaves.card := by omega
        _ = (DecompTree.node X l r).leaves.card := hcard.symm

omit [Fintype V] in
/-- The internal-node count is at most the leaf count. -/
theorem internalCount_le_leafCard (t : DecompTree V)
    (h : TreeDisjoint t) :
    t.internalCount ≤ t.leaves.card := by
  have h' := internalCount_succ_le_leafCard t h
  omega

/-- **Total internal-table bound.**  If the internal nodes have cut rank at
most `w`, the leaf set is contained in `A`, and sibling leaves are disjoint,
then the total number of internal table entries is at most
`|A| * 2 ^ w`. -/
theorem total_table_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Nat} {A : Finset V} {t : DecompTree V}
    (h : CutRankLe G w t) (hdisj : TreeDisjoint t)
    (hsub : t.leaves ⊆ A) :
    t.tableEntries G ≤ A.card * 2 ^ w := by
  have h1 := tableEntries_le h
  have h2 := internalCount_le_leafCard t hdisj
  have h3 : t.leaves.card ≤ A.card := Finset.card_le_card hsub
  have h4 : t.internalCount ≤ A.card := le_trans h2 h3
  exact le_trans h1 (Nat.mul_le_mul_right (2 ^ w) h4)

/-! ## Concrete sanity checks -/

/-- The inner two-leaf set of the `X3` demo. -/
def X06 : Finset (Fin 9) := {0, 6}

/-- The two-leaf inner cut has rank at most two. -/
theorem X06_rank_le_two : (cutMatrix grid3 X06).rank ≤ 2 := by
  have hcard : Fintype.card X06 = 2 := by decide
  simpa only [hcard] using Matrix.rank_le_card_height (cutMatrix grid3 X06)

/-- A two-node tree on the `X3` column cut of the `3 x 3` grid.  The inner
node is labelled by its actual leaf set `{0,6}`, not by `X1={0}`. -/
def demoTreeX3 : DecompTree (Fin 9) :=
  .node X3 (.node X06 (.leaf 0) (.leaf 6)) (.leaf 3)

/-- Its internal nodes are `X3` and `X06`. -/
theorem demoTreeX3_count : demoTreeX3.internalCount = 2 := by
  decide

/-- Its leaves are exactly the column `X3`. -/
theorem demoTreeX3_leaves : demoTreeX3.leaves = X3 := by
  decide

/-- The cut-rank hypothesis holds with `w = 3`. -/
theorem demoTreeX3_cutRank : CutRankLe grid3 3 demoTreeX3 := by
  refine ⟨X3_rank_le_three, ?_, trivial⟩
  exact ⟨le_trans X06_rank_le_two (by norm_num), trivial, trivial⟩

/-- The tree is disjoint. -/
theorem demoTreeX3_disjoint : TreeDisjoint demoTreeX3 := by
  refine ⟨?_, trivial, by decide⟩
  exact ⟨trivial, trivial, by decide⟩

/-- Concrete L2 check: the `X3` tree has at most `|X3| * 2^3 = 24`
internal table entries. -/
example : demoTreeX3.tableEntries grid3 ≤ 24 := by
  have h := total_table_le (G := grid3) (w := 3) (A := X3)
    demoTreeX3_cutRank demoTreeX3_disjoint (by decide)
  norm_num [X3] at h ⊢
  exact h

/-- The two-leaf set `{0,1}` used by the one-node demo. -/
def X01 : Finset (Fin 9) := {0, 1}

/-- The `{0,1}` cut has rank at most two (it is not the corner `X1={0}`). -/
theorem X01_rank_le_two : (cutMatrix grid3 X01).rank ≤ 2 := by
  have hcard : Fintype.card X01 = 2 := by decide
  simpa only [hcard] using Matrix.rank_le_card_height (cutMatrix grid3 X01)

/-- A one-node tree on the pair `{0,1}`, labelled by its actual leaf set. -/
def demoTreeX1 : DecompTree (Fin 9) :=
  .node X01 (.leaf 0) (.leaf 1)

/-- Its single internal node has rank at most two. -/
theorem demoTreeX1_cutRank : CutRankLe grid3 2 demoTreeX1 := by
  refine ⟨X01_rank_le_two, trivial, trivial⟩

/-- Concrete L2 check: the `{0,1}` tree has at most `2 * 2^2 = 8`
internal table entries. -/
example : demoTreeX1.tableEntries grid3 ≤ 8 := by
  have h := total_table_le (G := grid3) (w := 2) (A := ({0, 1} : Finset (Fin 9)))
    demoTreeX1_cutRank (by
      refine ⟨trivial, trivial, ?_⟩
      decide) (by decide)
  norm_num at h ⊢
  exact h

end Qatlib.Concepts.CutRankDp
