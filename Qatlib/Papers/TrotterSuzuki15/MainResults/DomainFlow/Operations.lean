/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-coordinate comparison for real noncommutative polynomials
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

variable {A B : Operator D} {F G : (C : Chart D) → C.Mat}

/-- A zero expression has no input requirements. -/
theorem copies_zero : Copies (0 : Operator D) (fun _ => 0) := by
  intro v
  refine ⟨∅,Set.finite_empty,?_⟩
  intro C _
  simp

/-- Addition preserves the finite-coordinate comparison. -/
theorem Copies.add (ha : Copies A F) (hb : Copies B G) :
    Copies (A + B) (fun C => F C + G C) := by
  intro v
  obtain ⟨s,hs,h⟩ := ha v
  obtain ⟨t,ht,g⟩ := hb v
  refine ⟨s ∪ t,hs.union ht,?_⟩
  intro C hC
  rw [Matrix.add_mulVec,h C (fun x hx => hC x (Or.inl hx)),
    g C (fun x hx => hC x (Or.inr hx)),LinearMap.add_apply,map_add]

/-- Subtraction preserves the finite-coordinate comparison. -/
theorem Copies.sub (ha : Copies A F) (hb : Copies B G) :
    Copies (A - B) (fun C => F C - G C) := by
  intro v
  obtain ⟨s,hs,h⟩ := ha v
  obtain ⟨t,ht,g⟩ := hb v
  refine ⟨s ∪ t,hs.union ht,?_⟩
  intro C hC
  rw [Matrix.sub_mulVec,h C (fun x hx => hC x (Or.inl hx)),
    g C (fun x hx => hC x (Or.inr hx)),LinearMap.sub_apply,map_sub]

/-- Real weights may be attached before passing to finite coordinates. -/
theorem Copies.smul (ha : Copies A F) (c : ℝ) :
    Copies (c • A) (fun C => c • F C) := by
  intro v
  obtain ⟨s,hs,h⟩ := ha v
  refine ⟨s,hs,?_⟩
  intro C hC
  rw [Matrix.smul_mulVec,h C hC,LinearMap.smul_apply]
  exact (map_smul (C.encode.restrictScalars ℝ) c (A v)).symm

/-- For a product, the outer operator only needs to be copied at
the image of the specified vector under the inner operator. -/
theorem Copies.mul (ha : Copies A F) (hb : Copies B G) :
    Copies (A * B) (fun C => F C * G C) := by
  intro v
  obtain ⟨s,hs,h⟩ := ha (B v)
  obtain ⟨t,ht,g⟩ := hb v
  refine ⟨s ∪ t,hs.union ht,?_⟩
  intro C hC
  rw [← Matrix.mulVec_mulVec,g C (fun x hx => hC x (Or.inr hx))]
  exact h C fun x hx => hC x (Or.inl hx)

/-- Every finite sum of copied operators can use a single chart. -/
theorem copies_sum {J : Type} {X : J → Operator D} {Y : J → (C : Chart D) → C.Mat}
    (s : Finset J) (h : ∀ i ∈ s, Copies (X i) (Y i)) :
    Copies (∑ i ∈ s, X i) (fun C => ∑ i ∈ s, Y i C) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (copies_zero (D := D))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite list and its elementwise matrix compression have
compatible sums. -/
theorem copies_list (xs : List (Operator D)) :
    Copies xs.sum (fun C => (xs.map (C.matrix)).sum) := by
  induction xs with
  | nil => exact copies_zero
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    exact (copies_letter x).add ih

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
