/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Class
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From finite Lie data to raw products of every fixed length

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The zero map belongs to a finite test family. -/
theorem vanishing (X : Operator D) : ControlledBy X 0 := by
  simpa only [zero_smul] using (identity X).scale 0

/-- The total generator itself lies in a one-dimensional test family. -/
theorem self_control (h : Skew X) : ControlledBy X X := by
  refine ⟨Unit,inferInstance,fun _ => X,fun _ => testable_skew h,?_,hull_mem _ ()⟩
  intro _
  change X * X - X * X ∈ _
  rw [sub_self]
  exact Submodule.zero_mem _

/-- Positive and zero powers remain in finite test families. -/
theorem ControlledBy.power (h : ControlledBy X A) (n : ℕ) : ControlledBy X (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact identity X
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- A finite sum of controlled observables is controlled. -/
theorem controlled_sum {ι : Type} {f : ι → Operator D} {s : Finset ι}
    (h : ∀ i ∈ s, ControlledBy X (f i)) : ControlledBy X (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact vanishing X
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An ordered product of any fixed length has a finite test family. -/
theorem controlled_list {xs : List (Operator D)} (h : ∀ A ∈ xs, ControlledBy X A) :
    ControlledBy X xs.prod := by
  induction xs with
  | nil => exact identity X
  | cons A xs ih =>
    rw [List.prod_cons]
    exact (h A (List.mem_cons_self ..)).mul (ih fun B hb => h B (List.mem_cons_of_mem A hb))

/-- The finite Lie conditions (1) give a test family for all elements
of the real span when the target generator belongs to that span. -/
theorem finite_lie (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H)
    (hx : X ∈ hull H) (hy : Y ∈ hull H) : ControlledBy X Y := by
  refine ⟨J,inferInstance,H,fun i => testable_skew (hs i),?_,hy⟩
  intro i
  have h : hull H ≤ (hull H).comap (ad (H i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hc i j
  have hp : ad (H i) X ∈ hull H := h hx
  have he : ad X (H i) = -ad (H i) X := (neg_sub _ _).symm
  rw [he]
  exact Submodule.neg_mem _ hp

/-- With every generator product defined on one common algebraic
domain, mere membership of this one compact trajectory gives bounded
values of each fixed raw product. No height bound is part of the input. -/
theorem word_bound (hU : Generated X U) (hz : Along U v z (Icc a b)) (hab : a ≤ b)
    (hs : ∀ i, Skew (H i)) (hc : ∀ i j, ad (H i) (H j) ∈ hull H)
    (hx : X ∈ hull H) (xs : List (Operator D)) (hw : ∀ A ∈ xs, A ∈ hull H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖xs.prod (z t)‖ ≤ M :=
  (controlled_list (fun _ h => finite_lie hs hc hx (hw _ h))).bound hU hz hab

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
