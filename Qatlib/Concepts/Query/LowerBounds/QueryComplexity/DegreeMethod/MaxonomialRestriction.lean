/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.ExactDegreeFourthComparison
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-!
# Maximum-degree monomials on faces of the Boolean cube

In the decision-tree argument used on p. 2 of [AaronsonBenDavidKothariRaoTal2020],
every maximum-degree monomial contains a sensitive block at every input. Its
coefficient survives after assigning the complementary coordinates.
-/

set_option autoImplicit false
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.ExactDegreeFourthComparison

namespace Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n : ℕ}

private def assignBit (i : Fin n) (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i b

private theorem chi_insert (i : Fin n) (T : Finset (Fin n)) :
    chiSet (insert i T) = assignBit i true (chiSet T) := by
  funext j
  by_cases h : j = i <;> simp [chiSet, assignBit, h]

private theorem coef_insert (f : (Fin n → Bool) → Bool) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) :
    mobiusCoef f (insert i S) =
      mobiusCoef (fun x => f (assignBit i true x)) S - mobiusCoef f S := by
  classical
  unfold mobiusCoef
  rw [Finset.sum_powerset_insert hi]
  have hneg : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (insert i S \ T).card * bval (f (chiSet T))) =
      -(∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card * bval (f (chiSet T))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have ht : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
    have he : insert i S \ T = insert i (S \ T) := by ext j; simp; grind
    rw [he, Finset.card_insert_of_notMem (fun h => hi (Finset.mem_sdiff.mp h).1), pow_succ]
    ring
  have hpos (T : Finset (Fin n)) : insert i S \ insert i T = S \ T := by
    ext j
    by_cases h : j = i <;> simp [h, hi]
  rw [hneg]
  simp only [chi_insert, hpos]
  ring

private theorem coef_assign_out (f : (Fin n → Bool) → Bool) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) (b : Bool) :
    mobiusCoef (fun x => f (assignBit i b x)) S =
      mobiusCoef f S + if b then mobiusCoef f (insert i S) else 0 := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    unfold mobiusCoef
    apply Finset.sum_congr rfl
    intro T hT
    have ht : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
    have he : assignBit i false (chiSet T) = chiSet T := by
      funext j
      by_cases h : j = i <;> simp [assignBit, chiSet, h, ht]
    simp only [he]
  | true =>
    simp only [↓reduceIte]
    linarith [coef_insert f hi]

private theorem coef_assign_in (f : (Fin n → Bool) → Bool) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (b : Bool) :
    mobiusCoef (fun x => f (assignBit i b x)) S = 0 := by
  let g := fun x => f (assignBit i b x)
  have he : (fun x => g (assignBit i true x)) = g := by
    funext x
    simp [g, assignBit, Function.update_idem]
  have h := coef_insert g (S := S.erase i) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hi, he, sub_self] at h
  exact h

/-- Assigning an arbitrary set of coordinates cannot raise the real multilinear degree.
A coefficient of maximum cardinality disjoint from those coordinates is preserved. -/
theorem maxonomial_restriction (f : (Fin n → Bool) → Bool) (H : Finset (Fin n))
    (a : Fin n → Bool) :
    mobiusDegree (fun x => f (combine H a x)) ≤ mobiusDegree f ∧
      ∀ S : Finset (Fin n), Disjoint S H → S.card = mobiusDegree f →
        mobiusCoef (fun x => f (combine H a x)) S = mobiusCoef f S := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    have he : (fun x => f (combine ∅ a x)) = f := by
      funext x
      apply congrArg f
      funext j
      simp [combine]
    simp [he]
  | @insert i H hi ih =>
    let g := fun x => f (combine H a x)
    have he : (fun x => f (combine (insert i H) a x)) =
        fun x => g (assignBit i (a i) x) := by
      funext x
      apply congrArg f
      funext j
      by_cases h : j = i <;> simp [combine, assignBit, h, hi]
    rw [he]
    constructor
    · apply Finset.sup_le
      intro S hS
      have hc := (Finset.mem_filter.mp hS).2
      by_contra! hcard
      apply hc
      by_cases h : i ∈ S
      · exact coef_assign_in g h _
      · rw [coef_assign_out g h]
        have hz : mobiusCoef g S = 0 := by
          by_contra hn
          exact (Nat.not_le_of_gt hcard) ((card_le_mobiusDegree hn).trans ih.1)
        have hz' : mobiusCoef g (insert i S) = 0 := by
          by_contra hn
          have hh := (card_le_mobiusDegree hn).trans ih.1
          rw [Finset.card_insert_of_notMem h] at hh
          omega
        simp [hz, hz']
    · intro S hd hc
      have h : i ∉ S := fun hm => Finset.disjoint_left.mp hd hm (Finset.mem_insert_self _ _)
      have hd' : Disjoint S H := hd.mono_right (Finset.subset_insert _ _)
      have hz : mobiusCoef g (insert i S) = 0 := by
        by_contra hn
        have hh := (card_le_mobiusDegree hn).trans ih.1
        rw [Finset.card_insert_of_notMem h, hc] at hh
        omega
      rw [coef_assign_out g h, hz, ite_self, add_zero]
      exact ih.2 S hd' hc

/-- Every positive maximum-degree support contains a block sensitive at each input. -/
theorem maxonomial_sensitive_at (f : (Fin n → Bool) → Bool) {S : Finset (Fin n)}
    (hn : S.Nonempty) (hc : mobiusCoef f S ≠ 0) (hd : S.card = mobiusDegree f)
    (x : Fin n → Bool) : ∃ B ⊆ S, BlockSensitive f x B := by
  classical
  let g := fun y => f (combine Sᶜ x y)
  have he : mobiusCoef g S = mobiusCoef f S :=
    (maxonomial_restriction f Sᶜ x).2 S disjoint_compl_right hd
  obtain ⟨T, _, hT⟩ := exists_sensitive_of_mobiusCoef (he ▸ hc) hn
  have hex : ∃ y, f x ≠ g y := by
    by_contra! h
    exact hT ((h _).symm.trans (h _))
  obtain ⟨y, hy⟩ := hex
  let B := S.filter fun i => x i ≠ y i
  refine ⟨B, Finset.filter_subset _ _, ?_⟩
  have hflip : flipBlock x B = combine Sᶜ x y := by
    funext i
    by_cases hi : i ∈ S <;> cases hx : x i <;> cases hyy : y i <;>
      simp [flipBlock, combine, B, hi, hx, hyy]
  exact (show f x ≠ f (flipBlock x B) by rw [hflip]; exact hy)

end Qatlib.Concepts.QueryComplexity.DegreeMethod
