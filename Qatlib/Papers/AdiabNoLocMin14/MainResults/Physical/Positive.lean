/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GraphOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict positivity and the ground direction on a connected graph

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


/-- A zero of a nonnegative eigenvector forces zeros on the entire neighborhood. -/
theorem zero_nearby (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 ≤ ψ i)
    (hz : ψ x = 0) (hxy : G.Adj x y) : ψ y = 0 := by
  have eq := site_eq he x
  rw [hz,mul_zero] at eq
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp eq.symm y
    ((G.mem_neighborFinset x y).mpr hxy)

/-- A zero propagates along an arbitrary walk. -/
theorem zero_walk (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 ≤ ψ i)
    (walk : G.Walk x y) (hx : ψ x = 0) : ψ y = 0 := by
  induction walk with
  | nil => exact hx
  | cons h _ ih => exact ih (zero_nearby he hp hx h)

/-- A nonnegative eigenvector with a zero on a connected graph vanishes identically. -/
theorem zero_everywhere (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 ≤ ψ i) (hx : ψ x = 0) : ψ = 0 := by
  funext y
  obtain ⟨walk⟩ := hc.preconnected x y
  exact zero_walk he hp walk hx

variable [Nonempty V]

/-- Strict positivity at each vertex for arbitrary real potentials. -/
theorem state_pos (hc : G.Connected) (W : V → ℝ) (x : V) : 0 < state G W x := by
  have hp (i : V) : 0 ≤ state G W i := abs_nonneg _
  apply (hp x).lt_of_ne
  intro hx
  have h := zero_everywhere hc (state_eq G W) hp hx.symm
  simpa [h] using state_mass G W

/-- Any strictly positive eigenvector gives the actual lowest level. -/
theorem lowest_of_pos (he : IsEigenstate G W ψ E) (hp : ∀ x, 0 < ψ x) :
    E = level G W := by
  obtain ⟨⟨a,ha,ea⟩,h⟩ :=
    stoquastic_positive_eigenvector_lowest _ (graph_sign G W) _ hp E he
  obtain ⟨⟨b,hb,eb⟩,h'⟩ := low_is_lowest (graph_real G W)
  exact le_antisymm (h _ _ hb eb) (h' _ _ ha ea)

/-- A ground eigenvector vanishing at a vertex is zero. -/
theorem vanish (hc : G.Connected) (he : IsEigenstate G W u (level G W))
    (hx : u x = 0) : u = 0 := by
  have hh : IsEigenstate G W (fun i => |u i|) (level G W) :=
    magnitude_ground (graph_real G W) (graph_sign G W) he
  have hz := zero_everywhere (x := x) hc hh (fun i => abs_nonneg _) (by simp [hx])
  funext i
  exact abs_eq_zero.mp (congrFun hz i)

/-- Every real ground direction is a scalar multiple of the positive one. -/
theorem unique_ground (hc : G.Connected) (he : IsEigenstate G W u (level G W)) :
    ∃ t : ℝ, u = t • state G W := by
  obtain ⟨i⟩ := ‹Nonempty V›
  let t := u i/state G W i
  have hx : (u - t • state G W) i = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero]
    exact (div_mul_cancel₀ _ (state_pos hc W i).ne').symm
  have hu : IsEigenstate G W (u-t • state G W) (level G W) := by
    have hs := state_eq G W
    unfold IsEigenstate at *
    rw [mulVec_sub,mulVec_smul,he,hs,smul_sub,smul_comm t]
  exact ⟨t,sub_eq_zero.mp (vanish hc hu hx)⟩

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
