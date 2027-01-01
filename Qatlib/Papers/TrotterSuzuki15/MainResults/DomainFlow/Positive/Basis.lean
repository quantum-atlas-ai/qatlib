/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A countably infinite Lie basis containing the two actual summands
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- Extend the active pair to a basis using only the countable
family of genuine unitary-generator directions. -/
def indices : Set ℕ := active_independent.extend (Set.subset_univ _)

/-- Both active terms are included in this basis. -/
theorem first_two : 0 ∈ indices ∧ 1 ∈ indices := by
  have h : ({0,1} : Set ℕ) ⊆ indices := active_independent.subset_extend (Set.subset_univ _)
  exact ⟨h (by simp),h (by simp)⟩

/-- Each literal basis direction is an actual generator. -/
def basisOp (i : indices) : Operator Packet := symbol i.val

/-- This basis spans the entire perturbed Lie algebra and is real
linearly independent. -/
theorem basis :
    LinearIndependent ℝ basisOp ∧ Submodule.span ℝ (Set.range basisOp) = span := by
  refine ⟨active_independent.linearIndepOn_extend (Set.subset_univ _),?_⟩
  have h := active_independent.span_image_extend_eq_span_image (Set.subset_univ _)
  rw [Set.image_univ,Set.image_eq_range] at h
  exact h

/-- Every basis bracket has a finitely supported row of actual
real structure constants in the sense of (1). -/
theorem rows (i j : indices) : ∃ c : indices →₀ ℝ,
    ad (basisOp i) (basisOp j) = c.sum (fun k a => a • basisOp k) := by
  have h : ad (basisOp i) (basisOp j) ∈ Submodule.span ℝ (Set.range basisOp) := by
    rw [basis.2]
    exact bracket_mem i.val j.val
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  exact ⟨c,hc.symm⟩

/-- A finite basis would imply accuracy at the chosen segment
count by the finite Lie theorem, contradicting separation. -/
theorem infinite : indices.Infinite := by
  intro h
  let : Fintype indices := h.fintype
  let : Nonempty indices := ⟨⟨0,first_two.1⟩⟩
  have hr (i j : indices) : ∃ c : indices → ℝ,
      ∑ k, c k • basisOp k = ad (basisOp i) (basisOp j) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [basis.2]
    exact bracket_mem i.val j.val
  choose γ he using hr
  apply excludes_finite basisOp γ
  refine ⟨?_,fun i => (family i.val).skew,fun i j => (he i j).symm,exact_sum⟩
  intro f hf
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact ⟨⟨0,first_two.1⟩,rfl⟩
  exact ⟨⟨1,first_two.2⟩,rfl⟩

/-- A countably infinite real Lie basis containing the active
pair, all of whose generators have physical unitary groups. -/
theorem actual_basis :
    indices.Infinite ∧ LinearIndependent ℝ basisOp ∧
    Submodule.span ℝ (Set.range basisOp) = span ∧
    basisOp ⟨0,first_two.1⟩ = drift.gen ∧ basisOp ⟨1,first_two.2⟩ = reversePulse.gen ∧
    (∀ i, Skew (basisOp i)) ∧ (∀ i, ∃ U, Generated (basisOp i) U) ∧
    ∀ i j, ∃ c : indices →₀ ℝ, ad (basisOp i) (basisOp j) = c.sum (fun k a => a • basisOp k) :=
  ⟨infinite,basis.1,basis.2,rfl,rfl,fun i => (family i.val).skew,
    fun i => ⟨_,(family i.val).generated⟩,rows⟩

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
