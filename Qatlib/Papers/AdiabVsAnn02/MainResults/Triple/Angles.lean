/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.RootCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two actual polar minimizers of Eq. (23)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

variable {θ φ : ℝ}

/-- Weight associated with a polar angle on [0,π]. -/
def weight (θ : ℝ) := (1-cos θ)/2

/-- Polar angle corresponding to a weight fraction. -/
def angleOf (u : ℝ) := arccos (1-2*u)

/-- Global minimum of the original angular potential. -/
def AngleBest (q : ℕ) (s θ : ℝ) :=
  θ ∈ Set.Icc (0:ℝ) π ∧ ∀ φ ∈ Set.Icc (0:ℝ) π,
    effectivePotential q θ s ≤ effectivePotential q φ s

/-- Equal global minima of the angular potential on the two sides of π/2. -/
def Wells (q : ℕ) (s θ φ : ℝ) :=
  s ∈ Set.Ioo (0:ℝ) 1 ∧ θ < π/2 ∧ π/2 < φ ∧ AngleBest q s θ ∧ AngleBest q s φ

/-- Weight fractions of polar angles are always physical. -/
theorem weight_range (θ : ℝ) : weight θ ∈ Set.Icc (0:ℝ) 1 := by
  unfold weight
  exact ⟨by linarith only [cos_le_one θ],by linarith only [neg_one_le_cos θ]⟩

/-- Angle and weight are inverse on the intended interval. -/
theorem angle_of_weight (hθ : θ ∈ Set.Icc (0:ℝ) π) : angleOf (weight θ) = θ := by
  rw [angleOf,weight,show 1-2*((1-cos θ)/2)=cos θ by ring,arccos_cos hθ.1 hθ.2]

/-- The original angle potential equals the weight-space potential. -/
theorem weight_eq (q : ℕ) (s : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) π) :
    effectivePotential q θ s = V q s (weight θ) := by
  have h := angle q s (weight_range θ)
  rw [← angle_of_weight hθ]
  exact h.trans (by rw [angle_of_weight hθ])

/-- A minimizing weight produces a genuine minimizing angle. -/
theorem Best.angular (h : Best q s u) : AngleBest q s (angleOf u) := by
  refine ⟨⟨arccos_nonneg _,arccos_le_pi _⟩,fun φ hφ => ?_⟩
  rw [weight_eq q s hφ,angleOf,angle q s h.1]
  exact h.2 _ (weight_range _)

/-- A minimizing angle conversely produces a minimizing weight. -/
theorem AngleBest.scaled (h : AngleBest q s θ) : Best q s (weight θ) := by
  refine ⟨weight_range _,fun u hu => ?_⟩
  rw [← weight_eq q s h.1,← angle q s hu]
  exact h.2 _ ⟨arccos_nonneg _,arccos_le_pi _⟩

/-- The change of variables preserves strict order on the polar interval. -/
theorem weight_strict : StrictMonoOn weight (Set.Icc (0:ℝ) π) := by
  intro θ hθ φ hφ h
  unfold weight
  linarith only [strictAntiOn_cos hθ hφ h]

/-- Coexistence in weight coordinates gives coexistence in angle coordinates. -/
theorem Crossing.wells (h : Crossing q s) : ∃ θ φ, Wells q s θ φ := by
  obtain ⟨hs,u,v,hu,hv,hl,hr⟩ := h
  exact ⟨angleOf u,angleOf v,hs,arccos_lt_pi_div_two.mpr (by linarith only [hl]),
    pi_div_two_lt_arccos.mpr (by linarith only [hr]),hu.angular,hv.angular⟩

/-- The angular crossing condition also implies the one in weight coordinates. -/
theorem Wells.crossing (h : Wells q s θ φ) : Crossing q s := by
  obtain ⟨hs,hl,hr,hu,hv⟩ := h
  have hm : π/2 ∈ Set.Icc (0:ℝ) π := ⟨pi_div_two_pos.le,by linarith only [pi_pos]⟩
  have he : weight (π/2) = 1/2 := by rw [weight,cos_pi_div_two,sub_zero]
  exact ⟨hs,_,_,hu.scaled,hv.scaled,(weight_strict hu.1 hm hl).trans_eq he,
    he.symm.trans_lt (weight_strict hm hv.1 hr)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
