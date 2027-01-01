/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Bottleneck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Converting the least reversible-flow cut into the Hamiltonian minimum

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

/-- A near side has mass at most one half, hence admits the flow lower bound. -/
theorem near_cut (hE : E < 0) (h : ∀ i, P.mass i = ψ i^2)
    (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j)
    (hc : P.cuts.Nonempty) (S : Finset V) (hs : 0 < side ψ S)
    (ht : side ψ S ≤ side ψ Sᶜ) :
    -E*P.conductance hc ≤ ratio G ψ S := by
  have hh : side ψ S ≤ 1/2 := by linarith [sides (side_total h) S]
  rw [ratio,min_eq_left ht,frontier_eq hw,le_div_iff₀ hs,side_eq h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.conductance_mul_mass_le hc S ((side_eq h S) ▸ hh))
    (neg_pos.mpr hE).le

/-- The minimizing cut attains the same scaled ratio, with the two-sided denominator. -/
theorem ratio_min (hE : E < 0) (h : ∀ i, P.mass i = ψ i^2)
    (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j)
    (hc : P.cuts.Nonempty) :
    IsLeast (ratios G ψ) (-E*P.conductance hc) := by
  constructor
  · obtain ⟨S,hS,he⟩ := P.conductance_attained hc
    have hs := (P.mem_cuts S).mp hS
    rw [← side_eq h] at hs
    have ht : side ψ S ≤ side ψ Sᶜ := by linarith [sides (side_total h) S,hs.2]
    refine ⟨S,hs.1,hs.1.trans_le ht,?_⟩
    rw [he,ratio,min_eq_left ht,side_eq h,frontier_eq hw,← mul_div_assoc]
  · rintro _ ⟨S,hs,ht,rfl⟩
    rcases le_total (side ψ S) (side ψ Sᶜ) with hm | hm
    · exact near_cut hE h hw hc S hs hm
    rw [← complement G ψ S]
    exact near_cut hE h hw hc Sᶜ ht (by rwa [compl_compl])

/-- Equation (34) expressed through the stationary flow. -/
theorem bottleneck_eq (hE : E < 0) (h : ∀ i, P.mass i = ψ i^2)
    (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j)
    (hc : P.cuts.Nonempty) :
    bottleneck G ψ = -E*P.conductance hc := (ratio_min hE h hw hc).csInf_eq

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
