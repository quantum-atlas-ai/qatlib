/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops.Family
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Bipartite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A cut missing only the two closing edges

Alternate the local bipartition with the parity of the cell
index. Every chord and vertical link crosses, as does every
forward edge other than possibly the two closing ones.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

open SimpleGraph Graph Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable {m : ℕ}

/-- All edges not cut by a specified string. -/
def missed (x : Vertex m → Bool) :=
  (graph m).edgeFinset.filter fun e => parity x e = 1

/-- The missed edges account exactly for the objective deficit. -/
theorem accounting (x : Vertex m → Bool) :
    cut (graph m).edgeFinset x + (missed x).card = ((graph m).edgeFinset.card : ℝ) := by
  rw [cut,missed,Finset.card_filter,Nat.cast_sum,← Finset.sum_add_distrib]
  trans ∑ _ ∈ (graph m).edgeFinset, (1:ℝ)
  · refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [parity_mk,sgn]
      split <;> norm_num
  · simp

/-- The explicit two-track coloring. -/
def coloring (u : Vertex m) := shade u.2 ^^ decide (u.1.val % 2 = 0)

/-- Closing edge of one track. -/
def seam (m : ℕ) (b : Bool) : Sym2 (Vertex m) :=
  s((Fin.last m,b,14),(0,b,0))

private theorem forward_bad {u : Vertex m} (h : coloring u = coloring (next u)) :
    s(u,next u) = seam m u.2.1 := by
  by_cases hp : u.2.2 = 14
  · have hs := (shade_rule.2 u.2).mpr hp
    simp only [coloring,next,hs,ite_eq_left hp,Bool.xor_right_inj,decide_eq_decide] at h
    have hu : u.1 = Fin.last m := by
      by_contra hn
      rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last _) hn)] at h
      omega
    rcases u with ⟨j,b,i⟩
    change i = 14 at hp
    change j = Fin.last m at hu
    subst j
    subst i
    have he : Fin.last m+1 = 0 := Fin.ext (by rw [Fin.val_add_one]; simp)
    simp only [next,move,ite_true,seam,he,show (14:Fin 15)+1=0 by decide]
  · simp only [coloring,next,ite_eq_right hp,Bool.xor_left_inj] at h
    exact (hp ((shade_rule.2 u.2).mp h.symm)).elim

private theorem reverse_step (x : Vertex m) : next (previous x) = x := by
  have he : ∀ i : Fin 15, i-1 = 14 ↔ i = 0 := by decide
  rcases x with ⟨j,s,i⟩
  simp [previous,next,move,he]
  split <;> simp_all

/-- Any edge omitted by this explicit cut is a closing edge. -/
theorem missed_subset (m : ℕ) :
    missed (coloring (m := m)) ⊆ Finset.univ.image (seam m) := by
  intro e he
  obtain ⟨ha,h⟩ := Finset.mem_filter.mp he
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [parity_mk,sgn] at h
    have hv : coloring u = coloring v := by
      by_contra hn
      rw [ite_eq_right hn] at h
      norm_num at h
    have hu : (graph m).Adj u v := mem_edgeFinset.mp ha
    obtain ⟨d,rfl⟩ := hu
    apply Finset.mem_image.mpr
    fin_cases d
    · exact ⟨u.2.1,Finset.mem_univ _,(forward_bad hv).symm⟩
    · change coloring u = coloring (previous u) at hv
      have hf := forward_bad (u := previous u) (by rw [reverse_step,hv])
      rw [reverse_step] at hf
      exact ⟨(previous u).2.1,Finset.mem_univ _,hf.symm.trans Sym2.eq_swap⟩
    · change coloring u = coloring (u.1,mate u.2) at hv
      exact (shade_rule.1 u.2 (Bool.xor_left_inj.mp hv).symm).elim

/-- The optimal cut loses at most two edges at every size. -/
theorem best_lower (m : ℕ) :
    ((graph m).edgeFinset.card : ℝ) - 2 ≤ best (instanceOf (graph m)) := by
  have h : (missed (coloring (m := m))).card ≤ 2 :=
    (Finset.card_le_card (missed_subset m)).trans
      (Finset.card_image_le.trans (by simp))
  have he : ((missed (coloring (m := m))).card : ℝ) ≤ 2 := by exact_mod_cast h
  apply le_trans _ (best_cut.2 (Set.mem_range_self (coloring (m := m))))
  linarith only [he,accounting (coloring (m := m))]

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
