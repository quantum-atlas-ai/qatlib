/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Maxima
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-dimensional Lie closure acting on an arbitrary common domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

variable {J : Type} [Fintype J]
  {hs : List (Flow D)} {X : Flow D} {H : J → Operator D}
  {γ : J → J → J → ℝ} {B y t : ℝ}


/-- Real span of the finite family used to close all commutators. -/
def hull (H : J → Operator D) := Submodule.span ℝ (Set.range H)

/-- A representation of the finite-dimensional relations on a
common invariant domain. The last two conditions specify the
regularity of the individual and total physical actions. -/
structure Represents (hs : List (Flow D)) (X : Flow D)
    (H : J → Operator D) (γ : J → J → J → ℝ) : Prop where
  /-- Each summand occurs in the closing family. -/
  active : ∀ g ∈ hs, ∃ i, g.gen = H i
  /-- Each commutator has the real structure constants in (1). -/
  relation : ∀ i j, ad (H i) (H j) = ∑ a, γ i j a • H a
  /-- The full physical infinitesimal generator is the sum. -/
  sum : X.gen = (hs.map Flow.gen).sum
  /-- A basis element differentiates along an individual group. -/
  derivative : ∀ g ∈ hs, ∀ i, Compatible g (H i)
  /-- A basis element acts continuously on the exact orbit. -/
  continuous : ∀ i, ∀ v : D, Continuous (fun s => H i (X.act s v))

omit [Fintype J] in
/-- Each represented basis element belongs to its real span. -/
theorem hull_mem (H : J → Operator D) (i : J) : H i ∈ hull H :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The Lie relations make the entire real span invariant under
brackets with any active summand. -/
theorem Represents.closed (h : Represents hs X H γ) (g : Flow D) (hg : g ∈ hs) :
    hull H ≤ (hull H).comap (ad g.gen) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := h.active g hg
  change ad g.gen (H j) ∈ hull H
  rw [hi,h.relation]
  exact (hull H).sum_mem fun a _ => (hull H).smul_mem _ (hull_mem H a)

/-- Basis-level derivative and continuity conditions suffice on
the whole observable space, including all nested brackets. -/
theorem Represents.exact (h : Represents hs X H γ) : Exact hs (hull H) X where
  member := by
    intro g hg
    obtain ⟨i,hi⟩ := h.active g hg
    rw [hi]
    exact hull_mem H i
  bracket := fun g hg _ hy => h.closed g hg hy
  derivative := by
    intro g hg
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h.derivative g hg i
  sum := h.sum
  continuous := by
    intro Y hy v
    induction hy using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨i,rfl⟩ := hY
      exact h.continuous i v
    | zero => exact continuous_const
    | add _ _ _ _ ih jh => exact ih.add jh
    | smul a _ _ ih => exact continuous_const.smul ih

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
