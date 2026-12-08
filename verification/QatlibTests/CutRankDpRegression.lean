module

import Qatlib.Concepts.CutRankDp.SignatureBound
import Qatlib.Concepts.CutRankDp.UpperBoundLaw
import Qatlib.Concepts.CutRankDp.JoinCostBound
import Qatlib.Concepts.CutRankDp.BagDPBound
meta import Qatlib.Concepts.CutRankDp.BagDPBound

/-! # Public consumers of cut-rank and bag-size bounds -/

set_option warningAsError true

open Qatlib.Concepts.CutRankDp

example {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ (ZMod 2)) :
    Nat.card (LinearMap.range M.mulVecLin) = 2 ^ M.rank :=
  natCard_range_mulVecLin M

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (signatureMap G X)) = 2 ^ (cutMatrix G X).rank :=
  signature_card G X

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Nat.card (LinearMap.range (fullSignatureMap G X)) = 2 ^ (fullCutMatrix G X).rank :=
  fullSignature_card G X

example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (cutMatrix G X).rank ≤ (fullCutMatrix G X).rank :=
  cutRank_le_fullRank G X

example {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Nat}
    {A : Finset V} {t : DecompTree V} (h : CutRankLe G w t)
    (hdisj : TreeDisjoint t) (hsub : t.leaves ⊆ A) :
    t.tableEntries G ≤ A.card * 2 ^ w :=
  total_table_le h hdisj hsub

example {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Nat}
    {t : DecompTree V} (h : CutRankLe G w t) (hdisj : TreeDisjoint t) :
    JoinCost G t ≤ (t.leaves.card - 1) * 2 ^ (2 * w) :=
  joinCost_le_leaf h hdisj

example {w : Nat} {t : NiceNode} (h : BagBound w t) :
    totalCost t ≤ nodeCount t * 2 ^ (w + 1) :=
  totalCost_le h

private def bagCost : Nat :=
  totalCost (.introduce 2 (.leaf 1))

-- The executable check loads the leaf at the meta stage as well.
#guard bagCost = 6

example : bagCost = 6 := by rfl
