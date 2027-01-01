/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From single peakedness to the interpolated bound (75)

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


/-- The exact peak hypothesis, expressed on a positive physical eigenstate before s=1. -/
def PeakedAt (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :=
  ∃ (ψ : V → ℝ) (E : ℝ), (∀ x, 0 < ψ x) ∧
    pathOp G W s *ᵥ ψ = E • ψ ∧ IsSinglePeaked G ψ

/-- The ground energy before the final point comes from the rescaled graph problem. -/
theorem rescaled_level [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (hs : s < 1) :
    low (path_real G W s) = (1-s)*level G (rescaled W s) := by
  rw [← add_zero ((1-s)*_)]
  refine low_affine _ _ (sub_pos.mpr hs).le ?_
  intro u
  simp only [qform,path_scale G W hs,smul_mulVec,dotProduct_smul,smul_eq_mul,zero_mul,add_zero]

/-- Any witness to the hypothesis before the endpoint is automatically a ground direction. -/
theorem witness_ground [Nonempty V] (hs : s < 1) (hp : ∀ i, 0 < ψ i)
    (he : pathOp G W s *ᵥ ψ = E • ψ) :
    E = low (path_real G W s) := by
  have h := lowest_of_pos (rescaled_state hs he) hp
  rw [rescaled_level G W hs,mul_comm]
  exact (div_eq_iff (sub_pos.mpr hs).ne').mp h

/-- The positive normalized state of the rescaled graph is valid for the original path. -/
theorem path_ground [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (hs : s < 1) :
    pathOp G W s *ᵥ state G (rescaled W s) =
      low (path_real G W s) • state G (rescaled W s) := by
  have h := state_eq G (rescaled W s)
  unfold IsEigenstate at h
  rw [rescaled_level G W hs,path_scale G W hs,smul_mulVec,h,mul_smul]

variable [Nontrivial V]

/-- The direct estimate before the endpoint has no dependence on the potential range. -/
theorem early_bound (hs : s < 1) (hp : PeakedAt G W s) :
    (1-s)/((Fintype.card V:ℝ)-1)^2 ≤ pathGap G W s := by
  obtain ⟨ψ,E,hp,he,h⟩ := hp
  rw [rescaled_gap G W hs,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (peak_gap (rescaled_state hs he) hp h) (sub_pos.mpr hs).le

/-- Equation (75) for a connected graph and any positive single-peaked ground state. -/
theorem equation_75 (hc : G.Connected) (hs : s < 1) (hs' : 0 ≤ s)
    (hp : PeakedAt G W s) :
    (1-s)/(2*(s/(1-s)*width W+G.maxDegree)*(Fintype.card V:ℝ)^2) ≤ pathGap G W s := by
  have hn : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V))
  have hw := mul_nonneg (div_nonneg hs' (sub_pos.mpr hs).le) (width_nonneg W)
  refine le_trans ?_ (early_bound hs hp)
  rw [div_eq_mul_one_div (1-s),div_eq_mul_one_div (1-s)]
  exact mul_le_mul_of_nonneg_left (coarser hn hw (degree_one hc)) (sub_pos.mpr hs).le

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
