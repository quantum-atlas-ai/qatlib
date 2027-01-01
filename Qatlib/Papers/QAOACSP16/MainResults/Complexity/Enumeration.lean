/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Nonconstant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Enumerating supports without access to the input laws

Every row uses a common list index on the clauses. Each clause
enumerates only the subsets of its own scope. Empty or out-of-range
entries fall back to that whole nonempty scope.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows

open PredicateFour.CSPFamily Selection
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [DecidableEq V] {k : ℕ}

/-- Row t of the local support list, with padding when needed. -/
def entry (S : Finset V) (t : Fin (2^k)) : Finset V :=
  ((S.powerset.erase ∅).toList[t.val]?).getD S

/-- No row selects a constant character or reads a new variable. -/
theorem valid {S : Finset V} (h : S.Nonempty) (t : Fin (2^k)) :
    (entry S t).Nonempty ∧ entry S t ⊆ S := by
  unfold entry
  cases he : (S.powerset.erase ∅).toList[t.val]? with
  | none => exact ⟨h,Finset.Subset.refl _⟩
  | some T =>
    obtain ⟨hn,hs⟩ := Finset.mem_erase.mp
      (Finset.mem_toList.mp (List.mem_of_getElem? he))
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hn,Finset.mem_powerset.mp hs⟩

/-- Each nonempty subterm in an allowed scope occurs at least once. -/
theorem covers {S T : Finset V} (hw : S.card ≤ k) (ht : T.Nonempty) (hi : T ⊆ S) :
    ∃ t : Fin (2^k), entry S t = T := by
  let L := (S.powerset.erase ∅).toList
  have hc : L.length ≤ 2^k := by
    unfold L
    rw [Finset.length_toList]
    refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) hw
  have hT : T ∈ L :=
    Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ht.ne_empty,Finset.mem_powerset.mpr hi⟩)
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hT
  refine ⟨⟨i,hi.trans_le hc⟩,?_⟩
  change (L[i]?).getD S = T
  rw [List.getElem?_eq_getElem hi,he]
  rfl

variable {P : Type} [Fintype V] [Fintype P] [DecidableEq P] (F : CSPFamily V P)
variable (hn : ∀ i, (F.scope i).Nonempty)

/-- A fixed row of the search, chosen independently of every sampled table. -/
def row (t : Fin (2^k)) : Selection F where
  pick i := entry (F.scope i) t
  active i := (valid (hn i) t).1
  inside i := (valid (hn i) t).2

/-- The row search includes at least as much total second moment
as any one simultaneous support selection. -/
theorem dominates (hw : F.BoundedArity k) (T : Selection F) :
    T.mass ≤ ∑ t : Fin (2^k), (row F hn t).mass := by
  simp only [Selection.mass]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨t,he⟩ := covers (hw i) (T.active i) (T.inside i)
  have h : T.drive.second i = (row F hn t).drive.second i := by
    simp only [Readout.Drive.second,Selection.drive,row,he]
  rw [h]
  exact Finset.single_le_sum (f := fun s : Fin (2^k) => (row F hn s).drive.second i)
    (fun s _ => Finset.sum_nonneg fun p _ =>
      mul_nonneg (F.law.nonneg p) (sq_nonneg _)) (Finset.mem_univ t)

/-- The algorithm need not know the index promised here. It will
evaluate assignment scores from every row. -/
theorem good_row (hw : F.BoundedArity k) {v : ℝ}
    (hm : ∃ T : Selection F, v * F.m ≤ T.mass) :
    ∃ t : Fin (2^k), (v/(2:ℝ)^k) * F.m ≤ (row F hn t).mass := by
  obtain ⟨T,hT⟩ := hm
  have h := hT.trans (dominates F hn hw T)
  by_contra! he
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (2^k)))
    (fun t _ => he t)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at hs
  exact (h.not_gt hs)

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows
