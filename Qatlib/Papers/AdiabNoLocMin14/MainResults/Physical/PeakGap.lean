/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.RouteBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A size bound from a single connected set of peaks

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


/-- Summing over all vertices except the anchoring peak gives the square of |V|−1. -/
theorem peak_mass [Nonempty V] (hp : ∀ i, 0 < ψ i) (hs : IsSinglePeaked G ψ)
    (hu : u ⬝ᵥ ψ = 0) :
    u ⬝ᵥ u ≤ ((Fintype.card V:ℝ)-1)^2*edgeForm G ψ (u/ψ) := by
  obtain ⟨z,hz⟩ := has_peak G ψ
  have hv := anchored hp hu z
  let f := u/ψ
  have ht := Finset.sum_le_sum (s := Finset.univ.erase z) fun i _ =>
    peak_difference hp hs hz f i
  have hc : (0:ℕ) < Fintype.card V := Fintype.card_pos
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ z),sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,sub_zero,Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ Fintype.card V from hc),Nat.cast_one,← mul_assoc,← sq] at ht
  exact hv.trans ht

/-- A single-peaked positive eigenstate forces an inverse quadratic gap.
This estimate uses no bound on the range of the potential. -/
theorem peak_gap [Nontrivial V] (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hs : IsSinglePeaked G ψ) :
    1/((Fintype.card V:ℝ)-1)^2 ≤ separation G W := by
  have hc : 1 < (Fintype.card V:ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card V)
  have hN : 0 < ((Fintype.card V:ℝ)-1)^2 := pow_pos (by linarith) _
  obtain ⟨v,hv,hm,hg⟩ := second_direction G W ψ
  have b := peak_mass hp hs hv
  rw [reweighted he hp, lowest_of_pos he hp] at b
  have e := b.trans (mul_le_mul_of_nonneg_left hg hN.le)
  rw [div_le_iff₀ hN]
  apply le_of_mul_le_mul_right _ hm
  linarith

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
