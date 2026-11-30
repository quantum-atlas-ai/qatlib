/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LiftAdversary20.MainResults.AdversaryBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fractional sensitive-block covers of completions

Lemmas 26 and 27 of [Anshu, Ben-David and Kundu, *On Query-to-Communication
Lifting for Adversary Bounds*](https://arxiv.org/html/2012.03415v1#S6).
We use the dual minimization formulation of fractional block sensitivity
stated at the start of Section 6. The feasible constraints and both value
inequalities are proved directly in that formulation.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace Qatlib.Papers.LiftAdversary20.MainResults

variable {n : ℕ}

/-- Total weight of the coordinates on which the two inputs differ. -/
noncomputable def disagreementCost (w : Fin n → ℝ) (x z : Fin n → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => x i ≠ z i), w i

/-- A completion and weights covering its sensitive blocks at each promised input. -/
def CompletionCover (f : PartialBoolFun n) (g : (Fin n → Bool) → Bool)
    (q : (Fin n → Bool) → Fin n → ℝ) : Prop :=
  (∀ x, x ∈ f.domain → g x = f.value x) ∧
    (∀ x i, 0 ≤ q x i) ∧ ZeroOutside f q ∧
    ∀ x z, x ∈ f.domain → g x ≠ g z → 1 ≤ disagreementCost (q x) x z

/-- The feasible objective bounds for the dual completion-cover program. -/
def completionCoverBoundSet (f : PartialBoolFun n) : Set ℝ :=
  {M | ∃ g q, CompletionCover f g q ∧ ∀ x, rowSum q x ≤ M}

/-- The least uniform row bound over all fractional covers and total completions. -/
noncomputable def completionCoverValue (f : PartialBoolFun n) : ℝ :=
  sInf (completionCoverBoundSet f)

private theorem disagreementCost_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x z : Fin n → Bool) : 0 ≤ disagreementCost w x z :=
  Finset.sum_nonneg (fun i _ => hw i)

/-- The minimum-overlap adversary constraint follows from a cover of any completion.
The hybrid uses the cheaper of the two weights at each disagreement. -/
theorem completionCover_to_cAdvFeasible {f : PartialBoolFun n}
    {g : (Fin n → Bool) → Bool} {q : (Fin n → Bool) → Fin n → ℝ}
    (h : CompletionCover f g q) : CAdvFeasible f q := by
  classical
  obtain ⟨hext, hnonneg, hzero, hcover⟩ := h
  refine ⟨hnonneg, hzero, ?_⟩
  intro x y hx hy hval
  let z : Fin n → Bool := fun i => if q x i ≤ q y i then y i else x i
  have hsum : disagreementCost (q x) x z + disagreementCost (q y) y z =
      ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), min (q x i) (q y i) := by
    unfold disagreementCost
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hxy : x i = y i
    · simp [z, hxy]
    · by_cases hq : q x i ≤ q y i
      · simp [z, hxy, hq]
      · simp [z, hxy, Ne.symm hxy, hq, min_eq_right (le_of_not_ge hq)]
  rw [← hsum]
  by_cases hvalz : g x = g z
  · have hyz : g y ≠ g z := by
      intro heq
      exact hval ((hext x hx).symm.trans (hvalz.trans (heq.symm.trans (hext y hy))))
    linarith [hcover y z hy hyz, disagreementCost_nonneg (hnonneg x) x z]
  · linarith [hcover x z hx hvalz, disagreementCost_nonneg (hnonneg y) y z]

private theorem overlap_le_cost_add {q : (Fin n → Bool) → Fin n → ℝ}
    (hnonneg : ∀ x i, 0 ≤ q x i) (x y z : Fin n → Bool) :
    (∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), min (q x i) (q y i)) ≤
      disagreementCost (q x) x z + disagreementCost (q y) y z := by
  classical
  unfold disagreementCost
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hxz : x i = z i
  · by_cases hyz : y i = z i
    · simp [hxz, hyz]
    · simp [hxz, hyz, Ne.symm hyz]
  · by_cases hyz : y i = z i
    · simp [hxz, hyz]
    · simp only [ite_eq_left hxz, ite_eq_left hyz]
      split_ifs
      · linarith [min_le_left (q x i) (q y i), hnonneg y i]
      · exact add_nonneg (hnonneg x i) (hnonneg y i)

/-- Doubling the adversary weights covers the completion given by a nearest
promised input, measured using each candidate's own weights. -/
theorem cAdvFeasible_to_completionCover {f : PartialBoolFun n}
    {q : (Fin n → Bool) → Fin n → ℝ} (hq : CAdvFeasible f q) :
    ∃ g, CompletionCover f g (fun x i => 2 * q x i) := by
  classical
  have hnonneg : ∀ x i, 0 ≤ (2 : ℝ) * q x i :=
    fun x i => mul_nonneg (by norm_num) (hq.1 x i)
  have hzero : ZeroOutside f (fun x i => 2 * q x i) := by
    intro x hx i
    simp [hq.2.1 x hx i]
  by_cases hdom : f.domain.Nonempty
  · have hmin (z : Fin n → Bool) : ∃ y ∈ f.domain, ∀ x ∈ f.domain,
        disagreementCost (q y) y z ≤ disagreementCost (q x) x z :=
      Set.exists_min_image f.domain (fun y => disagreementCost (q y) y z)
        (Set.toFinite _) hdom
    choose pick hpick hnearest using hmin
    let g : (Fin n → Bool) → Bool := fun z => f.value (pick z)
    have hext : ∀ x, x ∈ f.domain → g x = f.value x := by
      intro x hx
      by_contra hne
      have hlower := hq.2.2 (pick x) x (hpick x) hx hne
      have hcost := overlap_le_cost_add hq.1 (pick x) x x
      have hnear := hnearest x x hx
      have hself : disagreementCost (q x) x x = 0 := by simp [disagreementCost]
      linarith
    refine ⟨g, hext, hnonneg, hzero, ?_⟩
    intro x z hx hval
    have hne : f.value x ≠ f.value (pick z) := by
      simpa only [hext x hx, g] using hval
    have hlower := hq.2.2 x (pick z) hx (hpick z) hne
    have hcost := overlap_le_cost_add hq.1 x (pick z) z
    have hnear := hnearest z x hx
    have hscale : disagreementCost (fun i => 2 * q x i) x z =
        2 * disagreementCost (q x) x z := by
      simp only [disagreementCost, Finset.mul_sum]
    rw [hscale]
    linarith
  · exact ⟨f.value, fun _ _ => rfl, hnonneg, hzero, fun x _ hx _ => (hdom ⟨x, hx⟩).elim⟩

private theorem doubled_bound_mem {f : PartialBoolFun n} {M : ℝ}
    (hM : M ∈ cAdvBoundSet f) : 2 * M ∈ completionCoverBoundSet f := by
  obtain ⟨q, hq, hrows⟩ := hM
  obtain ⟨g, hg⟩ := cAdvFeasible_to_completionCover hq
  refine ⟨g, _, hg, fun x => ?_⟩
  simp only [rowSum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hrows x) (by norm_num)

private theorem completionCoverBoundSet_bddBelow (f : PartialBoolFun n) :
    BddBelow (completionCoverBoundSet f) := by
  refine ⟨0, ?_⟩
  rintro M ⟨g, q, hq, hrows⟩
  exact le_trans (rowSum_nonneg hq.2.1 (fun _ => false)) (hrows _)

/-- Lemma 26 in the dual cover formulation: completion costs at most twice
the classical adversary value. -/
theorem completionCoverValue_le_two_cAdv (f : PartialBoolFun n) :
    completionCoverValue f ≤ 2 * classicalAdversaryValue f := by
  rw [classicalAdversaryValue_eq, mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply le_csInf (cAdvBoundSet_nonempty f)
  intro M hM
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [mul_comm M]
  exact csInf_le (completionCoverBoundSet_bddBelow f) (doubled_bound_mem hM)

/-- Lemma 27 in the dual cover formulation: any completion cover gives
the same row bounds to the classical adversary program. -/
theorem cAdv_le_completionCoverValue (f : PartialBoolFun n) :
    classicalAdversaryValue f ≤ completionCoverValue f := by
  obtain ⟨M, hM⟩ := cAdvBoundSet_nonempty f
  rw [classicalAdversaryValue_eq, completionCoverValue]
  apply csInf_le_csInf (cAdvBoundSet_bddBelow f) ⟨2 * M, doubled_bound_mem hM⟩
  rintro B ⟨g, q, hq, hrows⟩
  exact ⟨q, completionCover_to_cAdvFeasible hq, hrows⟩

end Qatlib.Papers.LiftAdversary20.MainResults
