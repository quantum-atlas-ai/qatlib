/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Min–max identities relative to any positive eigenstate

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


section
variable [Nonempty V]

/-- The selected positive eigenstate also determines the one-dimensional ground subspace. -/
theorem span_pos (hc : G.Connected) (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hu : IsEigenstate G W u (level G W)) : ∃ t : ℝ, u = t • ψ := by
  obtain ⟨i⟩ := ‹Nonempty V›
  let t := u i/ψ i
  rw [lowest_of_pos he hp] at he
  have hx : (u-t • ψ) i = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ _ (hp i).ne').symm
  have hv : IsEigenstate G W (u-t • ψ) (level G W) := by
    unfold IsEigenstate at *
    rw [mulVec_sub,mulVec_smul,hu,he,smul_sub,smul_comm t]
  exact ⟨t,sub_eq_zero.mp (vanish hc hv hx)⟩

/-- Orthogonality to a strictly positive eigenstate suffices to test the second level. -/
theorem gap_form (hc : G.Connected) (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hu : u ⬝ᵥ ψ = 0) :
    separation G W*(u ⬝ᵥ u) ≤ qform (hamiltonian G W) u - E*(u ⬝ᵥ u) := by
  let h := graph_real G W
  obtain ⟨t,ht⟩ := span_pos hc he hp (u := ground h) (ground_eq h)
  have hv := penalty h u
  rw [ht,dotProduct_smul,hu,smul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero] at hv
  rw [separation,← lowest_of_pos he hp,sub_mul]
  exact sub_le_sub hv le_rfl

end

/-- Every trial direction admits an orthogonal test attaining at most the second energy. -/
theorem second_direction [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W ψ : V → ℝ) :
    ∃ u : V → ℝ, u ⬝ᵥ ψ = 0 ∧ 0 < u ⬝ᵥ u ∧
      qform (hamiltonian G W) u - level G W*(u ⬝ᵥ u) ≤ separation G W*(u ⬝ᵥ u) := by
  obtain ⟨u,hu,hm,he⟩ := plane_trial (graph_real G W) ψ
  refine ⟨u,(dotProduct_comm _ _).trans hu,hm,?_⟩
  rw [separation,sub_mul]
  exact sub_le_sub he le_rfl

/-- Connectedness rules out a second independent vector at the lowest level. -/
theorem gap_pos [Nontrivial V] (hc : G.Connected) (W : V → ℝ) :
    0 < separation G W := by
  let h := graph_real G W
  have he : low h ≤ second h := low_le h _
  apply sub_pos.mpr
  apply he.lt_of_ne
  intro h0
  have hx : IsEigenstate G W (excited h) (level G W) := by
    change hamiltonian G W *ᵥ excited h = low h • excited h
    rw [h0,excited_eq]
  obtain ⟨a,ha⟩ := unique_ground hc hx
  obtain ⟨b,hb⟩ := unique_ground hc (W := W) (u := ground h) (ground_eq h)
  have hw := excited_ground h
  rw [ha,hb,smul_dotProduct,dotProduct_smul,state_mass,smul_eq_mul,smul_eq_mul,mul_one] at hw
  rcases mul_eq_zero.mp hw with e | e
  · simpa [ha,e] using excited_unit h
  · simpa [hb,e] using ground_unit h

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
