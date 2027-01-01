/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.LocalBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bridge correction for all first-stage geometries

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Dimensionless center when k marks lie in each active clique. -/
def firstCenter (k : ℕ) : ℝ := k+1

/-- A fixed bounded region around the first resonance. -/
def Near (k : ℕ) (β : ℝ) := 3/2 ≤ β ∧ β ≤ (k:ℝ)+2

/-- First-stage inverse on the marked coordinates is well defined. -/
theorem Near.one_lt (h : Near k β) : 1 < β := by linarith [h.1]

/-- Uniform bound on the dimensionless rate. -/
theorem Near.bound (h : Near k β) : |β| ≤ (k:ℝ)+2 := by
  rw [abs_of_pos (by linarith [h.1] : 0 < β)]
  exact h.2

/-- Uniform bound on the marked weight. -/
theorem Near.weight (h : Near k β) : |markedWeight β| ≤ 2 := by
  rw [markedWeight,abs_of_pos (inv_pos.mpr (sub_pos.mpr h.one_lt)),
    inv_le_iff_one_le_mul₀ (sub_pos.mpr h.one_lt)]
  linarith [h.1]

/-- Exceptional bridge endpoints cannot be dropped at the time scale M^(3/2). -/
def correction (R : Finset (Label m)) (F : Finset (Vertex m)) (β : ℝ) :=
  lifted F β (F ∩ back R) -
    ((β * markedWeight β:ℝ):ℂ) • (lifted F β F - lifted F β (reverseSet F))

/-- Constant bound for a fixed number of marked vertices. -/
def correctionCap (p k : ℕ) : ℝ := (8*((k:ℝ)+2)+2)*p*k

/-- Exact cancellation, including all overlaps of the marked and reverse sets. -/
theorem correction_eq (hb : 1 < β) (R : Finset (Label m)) (F : Finset (Vertex m)) :
    potential F β (correction R F β) = indicator (F ∩ back R) -
      ((β*markedWeight β:ℝ):ℂ) • (indicator F - indicator (reverseSet F)) := by
  simp only [correction,map_sub,map_smul,potential_lifted hb]

/-- Free adjacency is the only part remaining after the diagonal inversion. -/
theorem correction_shift (hb : 1 < β) (he : (m:ℝ)*γ = β)
    (R : Finset (Label m)) (F : Finset (Vertex m)) :
    shifted F γ (correction R F β) = indicator (F ∩ back R) -
      ((β*markedWeight β:ℝ):ℂ) • (indicator F - indicator (reverseSet F)) -
      (γ:ℂ) • op (adjacency m) (correction R F β) := by
  rw [shifted_split,he,correction_eq hb]

/-- The correction has bounded norm and its adjacency image has
at most square-root growth, uniformly over all bridge placements. -/
theorem Layout.correction_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    LocalBound (correction R F β) (correctionCap R.card k) := by
  have hr := lifted_bound hm hb.1 F (reverseSet F)
  rw [reverse_card] at hr
  have hi := (lifted_bound hm hb.1 F (F ∩ back R)).mono
    (show (((F ∩ back R).card:ℝ)*2) ≤ F.card*2 by
      have ht := Finset.card_le_card (show F ∩ back R ⊆ F from Finset.inter_subset_left)
      gcongr)
  have hw : |β*markedWeight β| ≤ ((k:ℝ)+2)*2 := by
    rw [abs_mul]
    exact mul_le_mul hb.bound hb.weight (abs_nonneg _) (by positivity)
  refine (hi.sub (((lifted_bound hm hb.1 F F).sub hr).scale hw)).mono ?_
  rw [h.count,Nat.cast_mul,correctionCap]
  exact le_of_eq (by ring)

end Qatlib.Papers.WongMultimark16.Search.Physical
