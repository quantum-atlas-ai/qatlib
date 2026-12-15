/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Transition costs on a tree of bag sizes

The transition cost of a leaf, introduce, forget, or join node is two to the
power of its bag size. A uniform bound of `w + 1` on bag sizes gives total
cost at most the node count times `2 ^ (w + 1)`. The model records sizes and
transition costs, leaving the table contents to the consumer.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Concepts.CutRankDp

/-- Abstract nice-tree node.  Every constructor stores the size of its bag. -/
inductive NiceNode where
  | leaf (bagSize : Nat)
  | introduce (bagSize : Nat) (child : NiceNode)
  | forget (bagSize : Nat) (child : NiceNode)
  | join (bagSize : Nat) (left right : NiceNode)

/-- Every bag in the tree has size at most `w+1`. -/
def BagBound (w : Nat) : NiceNode → Prop
  | .leaf s => s ≤ w + 1
  | .introduce s c => s ≤ w + 1 ∧ BagBound w c
  | .forget s c => s ≤ w + 1 ∧ BagBound w c
  | .join s l r => s ≤ w + 1 ∧ BagBound w l ∧ BagBound w r

/-- Number of nodes (all node kinds). -/
def nodeCount : NiceNode → Nat
  | .leaf _ => 1
  | .introduce _ c => 1 + nodeCount c
  | .forget _ c => 1 + nodeCount c
  | .join _ l r => 1 + nodeCount l + nodeCount r

/-- Cost of one transition: `2 ^ bagSize`. -/
def stepCost : NiceNode → Nat
  | .leaf s => 2 ^ s
  | .introduce s _ => 2 ^ s
  | .forget s _ => 2 ^ s
  | .join s _ _ => 2 ^ s

/-- Total transition cost over all nodes. -/
def totalCost : NiceNode → Nat
  | .leaf s => 2 ^ s
  | .introduce s c => 2 ^ s + totalCost c
  | .forget s c => 2 ^ s + totalCost c
  | .join s l r => 2 ^ s + totalCost l + totalCost r

/-- A single node with a bounded bag costs at most `2 ^ (w+1)`. -/
theorem stepCost_le {w : Nat} {t : NiceNode} (h : BagBound w t) :
    stepCost t ≤ 2 ^ (w + 1) := by
  cases t with
  | leaf s => exact Nat.pow_le_pow_right (by norm_num) h
  | introduce s c => exact Nat.pow_le_pow_right (by norm_num) h.1
  | forget s c => exact Nat.pow_le_pow_right (by norm_num) h.1
  | join s l r => exact Nat.pow_le_pow_right (by norm_num) h.1

/-- **Total bag-DP transition cost.** -/
theorem totalCost_le {w : Nat} {t : NiceNode} (h : BagBound w t) :
    totalCost t ≤ nodeCount t * 2 ^ (w + 1) := by
  induction t with
  | leaf s =>
      simp only [totalCost, nodeCount]
      simpa [stepCost] using stepCost_le h
  | introduce s c ih =>
      rcases h with ⟨hs, hc⟩
      have hstep : 2 ^ s ≤ 2 ^ (w + 1) :=
        Nat.pow_le_pow_right (by norm_num) hs
      have hchild := ih hc
      simp only [totalCost, nodeCount]
      nlinarith
  | forget s c ih =>
      rcases h with ⟨hs, hc⟩
      have hstep : 2 ^ s ≤ 2 ^ (w + 1) :=
        Nat.pow_le_pow_right (by norm_num) hs
      have hchild := ih hc
      simp only [totalCost, nodeCount]
      nlinarith
  | join s l r ihL ihR =>
      rcases h with ⟨hs, hL, hR⟩
      have hstep : 2 ^ s ≤ 2 ^ (w + 1) :=
        Nat.pow_le_pow_right (by norm_num) hs
      have hleft := ihL hL
      have hright := ihR hR
      simp only [totalCost, nodeCount]
      nlinarith

/-! ## Concrete small checks -/

/-- Two-node introduce chain, bag size 3. -/
def demoIntroduce : NiceNode :=
  .introduce 3 (.leaf 3)

/-- Each bag in the introduce example has at most four entries. -/
theorem demoIntroduce_bound : BagBound 3 demoIntroduce := by
  norm_num [demoIntroduce, BagBound]

/-- The two transitions in the introduce example have total cost sixteen. -/
theorem demoIntroduce_cost : totalCost demoIntroduce = 16 := by
  norm_num [demoIntroduce, totalCost]

example : totalCost demoIntroduce ≤ 2 * 2 ^ (3 + 1) := by
  have h := totalCost_le (w := 3) demoIntroduce_bound
  norm_num [demoIntroduce, nodeCount] at h ⊢
  exact h

/-- Join node with two leaves, bag size 4. -/
def demoJoin : NiceNode :=
  .join 4 (.leaf 4) (.leaf 4)

/-- Each bag in the join example has at most four entries. -/
theorem demoJoin_bound : BagBound 3 demoJoin := by
  norm_num [demoJoin, BagBound]

/-- The three transitions in the join example have total cost forty-eight. -/
theorem demoJoin_cost : totalCost demoJoin = 48 := by
  norm_num [demoJoin, totalCost]

example : totalCost demoJoin ≤ 3 * 2 ^ (3 + 1) := by
  have h := totalCost_le (w := 3) demoJoin_bound
  norm_num [demoJoin, nodeCount] at h ⊢
  exact h

end Qatlib.Concepts.CutRankDp
