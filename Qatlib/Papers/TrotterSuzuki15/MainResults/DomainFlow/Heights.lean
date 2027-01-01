/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact and displaced heights for a finite closing family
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


/-- The sampled closing-family action norms on a specified arc. -/
def samples (H : J → Operator D) (z : ℝ → D) (t : ℝ) : Set ℝ :=
  ⋃ i, (fun s => ‖H i (z s)‖) '' Icc 0 t

/-- Largest norm among the represented closing directions over the arc. -/
def height (H : J → Operator D) (z : ℝ → D) (t : ℝ) := sSup (samples H z t)

variable {z : ℝ → D}

/-- Compactness of all action norms on one finite arc. -/
theorem compact_samples (hc : ∀ i, Continuous (fun s => H i (z s))) (t : ℝ) :
    IsCompact (samples H z t) := by
  apply isCompact_iUnion
  intro i
  exact isCompact_Icc.image (hc i).norm

/-- The computed height controls every point on the arc. -/
theorem height_bound (hc : ∀ i, Continuous (fun s => H i (z s))) {s : ℝ}
    (hu : s ∈ Icc 0 t) (i : J) : ‖H i (z s)‖ ≤ height H z t :=
  le_csSup (compact_samples hc t).bddAbove (mem_iUnion.mpr ⟨i,s,hu,rfl⟩)

/-- A single time and one closing direction attain the computed height. -/
theorem height_attained [Nonempty J] (hc : ∀ i, Continuous (fun s => H i (z s)))
    (ht : 0 ≤ t) : ∃ i, ∃ s ∈ Icc 0 t, ‖H i (z s)‖ = height H z t := by
  obtain ⟨i⟩ := ‹Nonempty J›
  have hn : (samples H z t).Nonempty :=
    ⟨_,mem_iUnion.mpr ⟨i,0,⟨le_rfl,ht⟩,rfl⟩⟩
  exact mem_iUnion.mp ((compact_samples hc t).sSup_mem hn)

/-- Nonnegativity of the attained height on a nonempty arc. -/
theorem height_nn [Nonempty J] (hc : ∀ i, Continuous (fun s => H i (z s)))
    (ht : 0 ≤ t) : 0 ≤ height H z t := by
  obtain ⟨i,s,_,he⟩ := height_attained hc ht
  rw [← he]
  exact norm_nonneg _

/-- The auxiliary heights needed for a single inverse pulse exist
automatically from the stated strong derivative condition. -/
theorem Represents.displaced (h : Represents hs X H γ) {f : Flow D}
    (hf : Fraction hs f) (v : D) (i : J) :
    Continuous (fun s => H i (f.act (-s) v)) := by
  have ha := h.exact.test hf (hull_mem H i)
  have hc : Continuous (fun s => H i (f.act s v)) :=
    continuous_iff_continuousAt.mpr fun t => (ha v t).continuousAt
  exact hc.comp continuous_neg

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
