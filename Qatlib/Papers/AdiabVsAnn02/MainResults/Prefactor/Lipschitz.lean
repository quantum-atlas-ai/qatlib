/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.SignedPhase
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform Lipschitz bounds at the two cusps of the momentum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- A closed inner band containing both wells. -/
def Admissible (a b c : ℝ) :=
  0 < c ∧ 2*c < a ∧ a < b ∧ b < 1-2*c

/-- The explicit band used in the displacement estimate is admissible. -/
theorem admissible (hw : Wells q t θ φ) :
    Admissible (weight θ) (weight φ) (margin (weight θ) (weight φ)) :=
  ⟨(margin_bounds hw).1,(margin_bounds hw).2.1,(locations hw).2.2,(margin_bounds hw).2.2⟩

/-- Both endpoints of the integration interval are strictly internal to the band. -/
theorem Admissible.wells (h : Admissible a b c) : a ∈ band c ∧ b ∈ band c := by
  obtain ⟨hc,h₁,h₂,h₃⟩ := h
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hc,h₁,h₂,h₃]

/-- A uniform Lipschitz bound, with the same constant as an upper bound. -/
theorem phase_lipschitz (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hc : Admissible (weight θ) (weight φ) c) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ u ∈ band c, momentum q t u ≤ L) ∧
      ∀ u ∈ band c, ∀ v ∈ band c, |momentum q t u-momentum q t v| ≤ L*|u-v| := by
  have h := (regular hw hq).mono (show band c ⊆ Set.Ioo (0:ℝ) 1 from fun _ hu => interior hc.1 hu)
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  let L : ℝ := K+1
  have hl : 1 ≤ L := le_add_of_nonneg_left K.coe_nonneg
  have hh : ∀ u ∈ band c, ∀ v ∈ band c,
      |momentum q t u-momentum q t v| ≤ L*|u-v| := by
    intro u hu v hv
    rw [signed_phase hw hq (interior hc.1 hu),signed_phase hw hq (interior hc.1 hv)]
    have he := hK.dist_le_mul u hu v hv
    rw [Real.dist_eq,Real.dist_eq] at he
    exact (abs_abs_sub_abs_le _ _).trans (he.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))
  refine ⟨L,hl,?_,hh⟩
  intro u hu
  have he := (abs_le.mp (hh u hu _ hc.wells.1)).2
  rw [ActionValues.phase_zero hw.2.2.2.1.scaled,sub_zero] at he
  have h₁ := interior hc.1 hu
  have h₂ := (locations hw).1
  exact he.trans (mul_le_of_le_one_right (zero_le_one.trans hl)
    (abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
