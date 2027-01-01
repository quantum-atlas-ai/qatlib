/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SignedWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Proposition 3 for every non-strictly shifted graph potential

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

variable [Nontrivial V]

/-- The two bounds for the actual quantum gap and the minimum of the printed ratios. -/
theorem conductance_bounds (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ x, 0 < ψ x) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0)
    (hn : ∑ i, ψ i^2 = 1) :
    bottleneck G ψ ^ 2/(2*(-E)) ≤ separation G W ∧
      separation G W ≤ 2*bottleneck G ψ := by
  have hE := negative_level hc he hp hd
  let P := groundStateFlow G he hp hE hd hn
  obtain ⟨h,hl,hu⟩ := ground_flow_cheeger G he hp hE hd hn
  have eh : bottleneck G ψ = -E*P.conductance h :=
    bottleneck_eq hE (fun _ => rfl) (from_flow he hp hE hd hn) h
  rw [eh,energy_gap hc he hp hE hd hn]
  have hpos := neg_pos.mpr hE
  constructor
  · have e : (-E*P.conductance h)^2/(2*(-E)) = -E*(P.conductance h ^ 2/2) := by
      field_simp [hE.ne]
    rw [e]
    exact mul_le_mul_of_nonneg_left hl hpos.le
  · rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hu hpos.le

/-- Equation (33) with the normalization and the weak sign condition of Proposition 3. -/
theorem proposition_three (hc : G.Connected) (hd : ∀ x, W x ≤ -(G.maxDegree:ℝ)) :
    level G W < 0 ∧
    -(1/(2*level G W))*bottleneck G (state G W)^2 ≤ separation G W ∧
    separation G W ≤ 2*bottleneck G (state G W) := by
  have h := diagonals hd
  have e := state_eq G W
  have hp := state_pos hc W
  have he := negative_level hc e hp h
  obtain ⟨h1,h2⟩ := conductance_bounds hc e hp h (normalized G W)
  refine ⟨he,le_trans (le_of_eq ?_) h1,h2⟩
  ring

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
