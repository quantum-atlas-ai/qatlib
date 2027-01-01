/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Ridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity and attainment for the full and one-sided minima
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- Minimum of the weight potential on a fixed closed interval. -/
def side (q : ℕ) (I : Set ℝ) (s : ℝ) := sInf (V q s '' I)

/-- Minimum energy of the weight potential. -/
def bottom (q : ℕ) := side q (Set.Icc (0:ℝ) 1)

/-- Joint continuity on the plane, including the two physical endpoints. -/
theorem continuous_V (q : ℕ) : Continuous (fun p : ℝ × ℝ => V q p.1 p.2) := by
  unfold V K gSym
  fun_prop

/-- Minimum of the potential over any fixed compact set varies continuously. -/
theorem continuous_side (q : ℕ) {I : Set ℝ} (hI : IsCompact I) : Continuous (side q I) :=
  hI.continuous_sInf (f := V q) (continuous_V q)

/-- The full scalar minimum is continuous along the path. -/
theorem continuous_bottom (q : ℕ) : Continuous (bottom q) :=
  continuous_side q isCompact_Icc

/-- At least one weight attains the indicated minimum. -/
theorem attain (q : ℕ) (s : ℝ) {I : Set ℝ} (hI : IsCompact I) (h : I.Nonempty) :
    ∃ u ∈ I, side q I s = V q s u := by
  exact hI.exists_sInf_image_eq h (show Continuous (V q s) by unfold V K gSym; fun_prop).continuousOn

/-- Minimum over a nonempty compact set is no larger than any of its costs. -/
theorem side_le (q : ℕ) (s : ℝ) {I : Set ℝ} (hI : IsCompact I) (hu : u ∈ I) :
    side q I s ≤ V q s u :=
  csInf_le (hI.image_of_continuousOn
    (show Continuous (V q s) by unfold V K gSym; fun_prop).continuousOn).bddBelow
    ⟨u,hu,rfl⟩

/-- Potential lower envelope on the physical interval. -/
theorem bottom_le (q : ℕ) (s : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    bottom q s ≤ V q s u := side_le q s isCompact_Icc hu

/-- Existence of a physical minimizer at every point of the path. -/
theorem best_exists (q : ℕ) (s : ℝ) : ∃ u, Best q s u ∧ bottom q s = V q s u := by
  obtain ⟨u,hu,he⟩ := attain q s isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one)
  exact ⟨u,⟨hu,fun v hv => he.symm.trans_le (bottom_le q s hv)⟩,he⟩

/-- A minimizer has value exactly the scalar lower envelope. -/
theorem Best.value (h : Best q s u) : bottom q s = V q s u := by
  obtain ⟨v,hv,he⟩ := best_exists q s
  exact le_antisymm (bottom_le q s h.1) ((h.2 _ hv.1).trans_eq he.symm)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
