/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.BasisRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Verification of an actual countably infinite real Lie basis
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- The displayed sequence is real-linearly independent. A
nontrivial finite relation would solve for its last nonzero index. -/
theorem independent : LinearIndependent ℝ direction := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra he
  let S := s.filter fun j => c j ≠ 0
  have hne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  let n := S.max' hne
  have hn : n ∈ S := Finset.max'_mem S hne
  have hc : c n ≠ 0 := (Finset.mem_filter.mp hn).2
  have hz : ∑ j ∈ S, c j • direction j = 0 := by
    refine Eq.trans ?_ h
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    have h₀ : c j = 0 := by
      by_contra h₀
      exact hj' (Finset.mem_filter.mpr ⟨hj,h₀⟩)
    rw [h₀,zero_smul]
  have hsum : ∑ j ∈ S.erase n, c j • direction j ∈ initial n := by
    apply (initial n).sum_mem
    intro j hj
    obtain ⟨hj',hjs⟩ := Finset.mem_erase.mp hj
    exact (initial n).smul_mem _ (initial_member
      (lt_of_le_of_ne (Finset.le_max' S j hjs) hj'))
  have heq := (Finset.add_sum_erase S (fun j => c j • direction j) hn).trans hz
  have ha : c n • direction n ∈ initial n := by
    rw [eq_neg_of_add_eq_zero_left heq]
    exact (initial n).neg_mem hsum
  apply new_direction n
  simpa only [inv_smul_smul₀ hc] using (initial n).smul_mem (c n)⁻¹ ha

/-- The real vector space whose basis consists of the two active
summands and the successive differentiated potentials. -/
def algebra := Submodule.span ℝ (Set.range direction)

/-- Each direction belongs to this real space of skew operators. -/
theorem member (n : ℕ) : direction n ∈ algebra :=
  Submodule.subset_span (Set.mem_range_self n)

/-- Commutators with one basis direction preserve the real span. -/
theorem closed_left (i : ℕ) : algebra ≤ algebra.comap (ad (direction i)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨k,_,a,_,he⟩ := one_row i j
  change ad (direction i) (direction j) ∈ algebra
  rw [he]
  exact algebra.smul_mem a (member k)

/-- The actual operator commutator closes for arbitrary real
linear combinations of these basis elements. -/
theorem closed {A B : Operator Packet} (ha : A ∈ algebra) (hb : B ∈ algebra) :
    ad A B ∈ algebra := by
  rw [skew_ad]
  apply algebra.neg_mem
  have h : algebra ≤ algebra.comap (ad B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ad B (direction i) ∈ algebra
    rw [skew_ad]
    exact algebra.neg_mem (closed_left i hb)
  exact h ha

/-- A genuine countably infinite real basis, with the first two
operators in the source sum and sparse real commutator rows. -/
theorem lie_data :
    LinearIndependent ℝ direction ∧ algebra = Submodule.span ℝ (Set.range direction) ∧
    direction 0 = drift.gen ∧ direction 1 = back.gen ∧
    (∀ i, Skew (direction i)) ∧
    (∀ i, ∃ U, Generated (direction i) U) ∧
    ∀ i j, ∃ c : ℕ →₀ ℝ, ad (direction i) (direction j) = c.sum (fun k a => a • direction k) := by
  refine ⟨independent,rfl,rfl,rfl,fun i => (basisFlow i).skew,
    fun i => ⟨_,(basisFlow i).generated⟩,fun i j => ?_⟩
  obtain ⟨k,_,a,_,he⟩ := one_row i j
  exact ⟨Finsupp.single k a,by rw [he,Finsupp.sum_single_index]; simp⟩

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
