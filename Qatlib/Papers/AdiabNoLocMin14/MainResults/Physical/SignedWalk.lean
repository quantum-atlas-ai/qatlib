/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.CutMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sign of the energy and detailed balance for the boundary case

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

/-- Equation (29) with the diagonal branch included. -/
theorem at_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (W ψ : V → ℝ)
    (E : ℝ) (x : V) : walkFlux G W ψ E x x = ψ x^2*((G.degree x:ℝ)+W x)/E := by
  rw [walkFlux,hamiltonian_apply,ite_eq_left rfl]
  ring

omit [DecidableEq V] in
/-- Diagonal nonpositivity follows from the maximum-degree convention. -/
theorem diagonals (hd : ∀ x, W x ≤ -(G.maxDegree:ℝ)) (x : V) :
    (G.degree x:ℝ)+W x ≤ 0 := by
  have he : (G.degree x:ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree x
  linarith [hd x]

/-- Off-diagonal weights of the stationary flow after multiplying by −E. -/
theorem from_flow (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (hE : E < 0) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0)
    (hn : ∑ i, ψ i^2 = 1) (i j : V) (hij : i ≠ j) :
    -E*(groundStateFlow G he hp hE hd hn).weight i j = edge G ψ i j := by
  change -E * walkFlux G W ψ E i j = _
  rw [walkFlux_cut G hij,edge]
  split
  · field_simp [hE.ne]
  · ring

variable [Nontrivial V]

/-- Even the non-strict cutoff in Proposition 3 forces E to be strictly negative. -/
theorem negative_level (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0) :
    E < 0 := by
  obtain ⟨x,y,_⟩ := exists_pair_ne V
  have hv : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hc.preconnected.degree_pos_of_nontrivial x)
  have ht := Finset.sum_pos (fun i _ => hp i) hv
  rw [← site_eq he] at ht
  by_contra! hh
  exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith [hd x]) (hp x).le)

/-- The stationary variance gap gives the physical eigenvalue difference with the sign in (30). -/
theorem energy_gap (hc : G.Connected) (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hE : E < 0) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0) (hn : ∑ i, ψ i^2 = 1) :
    separation G W = -E*(groundStateFlow G he hp hE hd hn).gap :=
  flow_gap hc he hp hE (fun _ => rfl) (from_flow he hp hE hd hn)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
