/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Splice
public import Qatlib.Papers.QAOACSP16.TypicalQaoa.LocalVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting the neighborhoods in Eq. (4.33)

A clause reads only the random parameters of clauses meeting
its scope. Two such parameter sets may intersect even when the
two scopes themselves are disjoint. A second incidence step
captures every possible dependence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Dependence

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open TypicalQaoa

variable {V : Type} [DecidableEq V] {m k D : ℕ} (R : Fin m → Finset V)

/-- Labels of constraints incident on a fixed site. -/
def atVertex (v : V) := Finset.univ.filter fun i => v ∈ R i

/-- All sampled predicate indices capable of affecting the i-th
one-layer clause expectation. -/
def labels (i : Fin m) := (R i).biUnion (atVertex R)

/-- Variables appearing in those incident constraints. -/
def region (i : Fin m) := (labels R i).biUnion R

/-- A shared site gives a label in the dependency set. -/
theorem touch {i j : Fin m} {v : V} (hi : v ∈ R i) (hj : v ∈ R j) :
    j ∈ labels R i :=
  Finset.mem_biUnion.mpr ⟨v,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩

/-- A clause is included among its own dependency indices when
its scope is nonempty. -/
theorem self {i : Fin m} (h : (R i).Nonempty) : i ∈ labels R i := by
  obtain ⟨_,hv⟩ := h
  exact touch R hv hv

/-- If two indices share a sampled parameter, then the second
clause must touch the region explored from the first one. -/
theorem separated {i j : Fin m} (hj : j ∉ (region R i).biUnion (atVertex R)) :
    Disjoint (labels R i) (labels R j) := by
  refine Finset.disjoint_left.mpr fun l hli hlj => ?_
  obtain ⟨v,hv,hl⟩ := Finset.mem_biUnion.mp hlj
  have h : v ∈ region R i := Finset.mem_biUnion.mpr ⟨l,hli,(Finset.mem_filter.mp hl).2⟩
  exact hj (Finset.mem_biUnion.mpr ⟨v,h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩)

variable (hw : ∀ i, (R i).card ≤ k) (hd : ∀ v, (atVertex R v).card ≤ D+1)
include hw hd

/-- At most k sites in the central clause and D additional
clauses with at most k−1 new sites at each one. -/
theorem region_bound (i : Fin m) : (region R i).card ≤ k*(k-1)*D+k := by
  let E (v : V) := (atVertex R v).erase i
  let W (v : V) := (E v).biUnion fun j => (R j).erase v
  have hc (v) (hv : v ∈ R i) : (W v).card ≤ D*(k-1) := by
    have he : (E v).card ≤ D := by
      rw [show E v = _ from rfl,Finset.card_erase_of_mem
        (show i ∈ atVertex R v by simp [atVertex,hv])]
      have := hd v
      omega
    refine le_trans ?_ (Nat.mul_le_mul_right (k-1) he)
    refine Finset.card_biUnion_le_card_mul _ _ _ fun j hj => ?_
    have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    rw [Finset.card_erase_of_mem hm]
    exact Nat.sub_le_sub_right (hw j) 1
  have hsub : region R i ⊆ (R i).biUnion W ∪ R i := by
    intro v hv
    obtain ⟨l,hl,hvl⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨w,hw',hlw⟩ := Finset.mem_biUnion.mp hl
    by_cases hm : v ∈ R i
    · exact Finset.mem_union.mpr (Or.inr hm)
    have hn : l ≠ i := by rintro rfl;exact hm hvl
    have hvw : v ≠ w := fun h => hm (h ▸ hw')
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
      ⟨w,hw',Finset.mem_biUnion.mpr ⟨l,Finset.mem_erase.mpr ⟨hn,hlw⟩,
        Finset.mem_erase.mpr ⟨hvw,hvl⟩⟩⟩))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [mul_right_comm k (k-1) D,mul_assoc k D]
  exact Nat.add_le_add ((Finset.card_biUnion_le_card_mul _ _ _ hc).trans
    (Nat.mul_le_mul_right _ (hw i))) (hw i)

/-- The exact variance bound for independent clause draws,
for any family of scores with the one-layer dependence sets. -/
theorem variance {P : Type} [Fintype P] [DecidableEq P] (p : Fin m → FinDist P)
    (f : Fin m → (Fin m → P) → ℝ)
    (hr : ∀ i ω, f i ω ∈ Set.Icc (0:ℝ) 1) (hl : ∀ i, uses (labels R i) (f i)) :
    (independentSampleLaw p).variance (fun ω => ∑ i, f i ω) ≤
      (m:ℝ) * (↑(k*(k-1)*D+k) : ℝ) * (↑(D+1:ℕ) : ℝ) :=
  local_clause_variance_bound _ f (region R) (atVertex R) hr (region_bound R hw hd) hd
    fun i j h => independent _ (hl i) (hl j) (separated R h)

end Qatlib.Papers.QAOACSP16.MainResults.Dependence
