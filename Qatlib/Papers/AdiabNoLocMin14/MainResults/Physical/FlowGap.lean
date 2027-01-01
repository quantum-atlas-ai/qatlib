/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Centering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact conversion factor between the variational and physical gaps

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

/-- Every stationary test has quotient at least the physical gap divided by −E. -/
theorem test_flow (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (h : ∀ i, P.mass i = ψ i^2)
    (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j) (f : V → ℝ) :
    separation G W*P.variance f ≤ -E*P.energy f := by
  rw [flow_form hw,← center_energy P,transform he,← center_mass h]
  exact gap_form hc he hp (center_normal h f)

/-- The minimizing perpendicular direction has precisely the gap Rayleigh quotient. -/
theorem attain_flow (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (h : ∀ i, P.mass i = ψ i^2)
    (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j) :
    ∃ f : V → ℝ, 0 < P.variance f ∧ separation G W*P.variance f = -E*P.energy f := by
  obtain ⟨u,hu,hm,hg⟩ := second_direction G W ψ
  have hv : P.variance (u/ψ) = u ⬝ᵥ u := by
    rw [← center_mass h,uncenter h hp hu,reweight hp]
  refine ⟨u/ψ,hm.trans_eq hv.symm,le_antisymm (test_flow hc he hp h hw _) ?_⟩
  rw [flow_form hw,reweighted he hp,hv,lowest_of_pos he hp]
  exact hg

/-- The physical separation equals −E times the infimum over all functions of
positive variance. The equality includes periodic ground-state walks. -/
theorem flow_gap (hc : G.Connected) (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hE : E < 0) (h : ∀ i, P.mass i = ψ i^2)
    (hw : ∀ i j, i ≠ j → -E*P.weight i j = edge G ψ i j) :
    separation G W = -E*P.gap := by
  have hpos : 0 < -E := neg_pos.mpr hE
  obtain ⟨f,hf,eq⟩ := attain_flow hc he hp h hw
  have hm : IsLeast P.quotients (separation G W / -E) := by
    constructor
    · refine ⟨f,hf,?_⟩
      rw [div_eq_div_iff hpos.ne' hf.ne',mul_comm _ (-E)]
      exact eq
    · rintro _ ⟨g,hg,rfl⟩
      rw [div_le_div_iff₀ hpos hg,mul_comm _ (-E)]
      exact test_flow hc he hp h hw _
  rw [ReversibleFlow.gap,hm.csInf_eq,mul_div_cancel₀ _ hpos.ne']

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
