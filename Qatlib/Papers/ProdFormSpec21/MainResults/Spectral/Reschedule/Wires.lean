/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Preserve
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Incidences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Disjoint data supports and distinct control slots in each row

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- Selecting a subset of each footprint and choosing a real coefficient
does not increase the number of controls or create an intersection. -/
theorem tap_row {s : υ → Finset (Fin N)} {l : List υ} (p : υ → τ)
    (hp : ∀ x, sites (p x) ⊆ s x) (c : ℝ) (hw : l.length ≤ w)
    (hd : l.Pairwise (fun a b => Disjoint (s a) (s b))) :
    (taps p c l).length ≤ w ∧ (taps p c l).Pairwise
      (fun a b => Disjoint (area sites a) (area sites b)) := by
  unfold taps
  rw [List.length_map, List.pairwise_map]
  exact ⟨hw, hd.imp (fun {a b} h => Disjoint.mono (hp a) (hp b) h)⟩

/-- Both halves of the symmetric pass respect the original width. -/
theorem mirror_rows (ht : DisjointGroups sites w gs) :
    DisjointGroups (area sites) w (mirror gs) := by
  intro l hl
  rw [mirror, List.mem_append, List.mem_reverse, or_self] at hl
  obtain ⟨us, hu, rfl⟩ := List.mem_map.mp hl
  exact tap_row id (fun _ => Finset.Subset.refl _) _ (ht us hu).1 (ht us hu).2

/-- Consecutive opposite pulses are run on separate rows.
Distinct pairs inside one matching use disjoint data supports. -/
theorem block_rows (hw : ps.length ≤ w)
    (hd : ps.Pairwise (fun p q => Disjoint (footprint sites p) (footprint sites q))) :
    DisjointGroups (area sites) w (block ps) := by
  have h₁ (c : ℝ) := tap_row (sites := sites) Prod.fst
    (fun p => show sites p.1 ⊆ footprint sites p from Finset.subset_union_left) c hw hd
  have h₂ (c : ℝ) := tap_row (sites := sites) Prod.snd
    (fun p => show sites p.2 ⊆ footprint sites p from Finset.subset_union_right) c hw hd
  intro l hl
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact h₁ _
  · exact h₂ _
  · exact h₁ _
  exact h₂ _

/-- The two colorings give one schedule valid on the same data and work registers. -/
theorem program_rows (ht : DisjointGroups sites w hs)
    (hd : DisjointGroups (footprint sites) w bs) :
    DisjointGroups (area sites) w (program hs bs) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact mirror_rows ht l h
  obtain ⟨ps, hp, h⟩ := List.mem_flatMap.mp h
  exact block_rows (hd ps hp).1 (hd ps hp).2 l h

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
