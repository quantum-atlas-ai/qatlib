/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attainment of the original trajectory maxima in an unbounded representation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The exact sum evolution and its observable orbits on the common
domain. Only continuity of each observed orbit is required here. -/
structure Exact (hs : List (Flow D)) (V : Submodule ℝ (Operator D))
    (X : Flow D) : Prop extends Regular hs V where
  /-- The target generator is exactly the sum of the summands. -/
  sum : X.gen = (hs.map Flow.gen).sum
  /-- Each regular observable is continuous along the exact orbit. -/
  continuous : ∀ Y ∈ V, ∀ v : D, Continuous (fun t => Y (X.act t v))

/-- All measurements on the exact orbit at the given number of
brackets. The seed and every bracket letter are original summands. -/
def values (hs : List (Flow D)) (X : Flow D) (v : D) (t : ℝ) (j : ℕ) : Set ℝ :=
  ⋃ g ∈ hs, ⋃ w ∈ choices hs j,
    (fun s => ‖nested g.gen w (X.act s v)‖) '' Icc 0 t

/-- The actual maximum in (4). Index j counts the j brackets in
a word of length j+1. -/
def maximum (hs : List (Flow D)) (X : Flow D) (v : D) (t : ℝ) (j : ℕ) : ℝ :=
  sSup (values hs X v t j)

variable {hs : List (Flow D)} {V : Submodule ℝ (Operator D)} {X : Flow D}

/-- Every unscaled bracket is again a regular observable. -/
theorem Regular.nested_mem (h : Regular hs V) (w : List (Flow D))
    (hw : ∀ g ∈ w, g ∈ hs) {Y : Operator D} (hy : Y ∈ V) :
    nested Y w ∈ V := by
  induction w generalizing Y with
  | nil => exact hy
  | cons g w ih =>
    exact ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      (h.bracket g (hw g List.mem_cons_self) Y hy)

/-- Compactness follows from the exact time interval and finitely
many generator words. The representation itself can be infinite. -/
theorem Exact.compact (h : Exact hs V X) (v : D) (t : ℝ) (j : ℕ) :
    IsCompact (values hs X v t j) := by
  apply hs.finite_toSet.isCompact_biUnion
  intro g hg
  apply (choices_finite hs j).isCompact_biUnion
  intro w hw
  exact isCompact_Icc.image (h.continuous _ (h.nested_mem w hw.2 (h.member g hg)) v).norm

/-- The supremum is attained by a concrete unscaled word and
a time in the original interval. -/
theorem Exact.attained (h : Exact hs V X) (hl : 0 < hs.length) (v : D)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    maximum hs X v t j ∈ values hs X v t j := by
  refine (h.compact v t j).sSup_mem ?_
  let g := hs[0]
  have hg : g ∈ hs := List.getElem_mem _
  have hw : List.replicate j g ∈ choices hs j := by
    refine ⟨List.length_replicate,fun a ha => ?_⟩
    exact (List.mem_replicate.mp ha).2.symm ▸ hg
  exact ⟨_,mem_iUnion₂.mpr ⟨g,hg,mem_iUnion₂.mpr ⟨_,hw,_,⟨le_rfl,ht⟩,rfl⟩⟩⟩

/-- The maximum controls every seed and every active word at the
indicated shifted time. -/
theorem Exact.measured (h : Exact hs V X) (v : D) {t s : ℝ} (hu : s ∈ Icc 0 t) :
    Measured hs (X.act s v) (maximum hs X v t) := by
  intro g hg w hw
  apply le_csSup (h.compact v t w.length).bddAbove
  exact mem_iUnion₂.mpr ⟨g,hg,mem_iUnion₂.mpr ⟨w,⟨rfl,hw⟩,s,hu,rfl⟩⟩

/-- Nonnegativity of the trajectory profile. -/
theorem Exact.nonnegative (h : Exact hs V X) (hl : 0 < hs.length) (v : D)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ maximum hs X v t j := by
  obtain ⟨g,_,hg⟩ := mem_iUnion₂.mp (h.attained hl v ht j)
  obtain ⟨w,_,s,_,he⟩ := mem_iUnion₂.mp hg
  exact he ▸ norm_nonneg _

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
