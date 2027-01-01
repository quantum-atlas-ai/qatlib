/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Clauses
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The original MaxCut predicate model

Each edge is one two-site predicate with values zero and one.
The preparation cost here is the cut itself, without a degree scaling.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace Graph

variable {p : ℕ}


variable (G : SimpleGraph V) [Fintype G.edgeSet]

omit [Fintype V] in
private theorem local_parity (e : Sym2 V) (x y : V → Bool)
    (h : ∀ w ∈ e.toFinset, x w = y w) : parity x e = parity y e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [parity_mk,parity_mk,h a (by simp),h b (by simp)]

/-- The MaxCut clause family, indexed by actual unordered edges. -/
def instanceOf : Clauses V (↥G.edgeFinset) where
  wires e := e.val.toFinset
  sat e x := decide (parity x e.val = -1)
  local_read e x y h := by rw [local_parity _ _ _ h]

omit [Fintype V] in
/-- Every predicate has arity at most two. -/
theorem width (e : ↥G.edgeFinset) : ((instanceOf G).wires e).card ≤ 2 := by
  change e.val.toFinset.card ≤ 2
  generalize e.val = a
  induction a using Sym2.inductionOn with
  | _ u v =>
    simp only [Sym2.toFinset_mk_eq]
    exact (Finset.card_insert_le _ _).trans (by simp)

omit [Fintype V] in
/-- Summing the satisfactions gives exactly Eq. (11). -/
theorem instance_cost : (instanceOf G).cost = cut G.edgeFinset := by
  funext x
  rw [Clauses.cost,cut,← Finset.sum_attach G.edgeFinset]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (if decide (parity x e.val = -1) then (1:ℝ) else 0) = _
  generalize e.val = a
  induction a using Sym2.inductionOn with
  | _ u v =>
    rw [parity_mk,Definitions.sgn]
    split <;> norm_num

/-- Expected score of a measured edge, with the original angles. -/
def edgeScore (β γ : Fin p → ℝ) (e : Sym2 V) : ℝ :=
  (1 - ∑ x, probability β γ (cut G.edgeFinset) x * parity x e) / 2

/-- The full mean decomposes as the sum of physical edge scores. -/
theorem mean_sum (β γ : Fin p → ℝ) :
    (instanceOf G).mean β γ = ∑ e ∈ G.edgeFinset, edgeScore G β γ e := by
  rw [Clauses.mean,instance_cost]
  conv_lhs =>
    arg 2
    ext x
    arg 2
    rw [cut]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [← mul_div_assoc,mul_sub,mul_one,← Finset.sum_div,Finset.sum_sub_distrib,
    probability_total,edgeScore]

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
