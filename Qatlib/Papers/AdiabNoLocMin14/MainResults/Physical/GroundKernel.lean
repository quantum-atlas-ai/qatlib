/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.LimitLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every directed edge of the ground-state walk has positive weight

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


open Chain

omit [DecidableEq V] in
/-- Strict inequality in section 4.2 gives positive holding probabilities. -/
theorem strict_diagonal (hd : ∀ x, W x < -(G.maxDegree:ℝ)) (x : V) :
    (G.degree x:ℝ)+W x < 0 := by
  have h : (G.degree x:ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree x
  linarith [hd x]

/-- Self-loops are positive under the strict diagonal hypothesis. -/
theorem hold (hd : ∀ x, (G.degree x:ℝ)+W x < 0)
    (hp : ∀ i, 0 < ψ i) (hE : E < 0) (x : V) : 0 < walkMatrix G W ψ E x x := by
  rw [walkMatrix,hamiltonian_apply,ite_eq_left rfl]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hd x) (hp x))
    (mul_neg_of_neg_of_pos hE (hp x))

/-- No strict sign is needed for positive off-diagonal transitions along edges. -/
theorem passage (W : V → ℝ) (ha : G.Adj x y) (hp : ∀ i, 0 < ψ i) (hE : E < 0) :
    0 < walkMatrix G W ψ E x y := by
  rw [walkMatrix,hamiltonian_apply,ite_eq_right ha.ne,ite_eq_left ha]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (hp y))
    (mul_neg_of_neg_of_pos hE (hp x))

/-- A graph walk gives a strictly positive entry at its own length. -/
theorem powered (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i) (hE : E < 0)
    (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0) (p : G.Walk x y) :
    p.length ∈ lengths (walkMatrix G W ψ E) x y := by
  have hs : Stochastic (walkMatrix G W ψ E) :=
    ⟨walkNonneg G W ψ E hd hp hE,walkMatrix_row_sum G he hp hE.ne⟩
  induction p with
  | nil =>
    rename_i i
    change 0 < (walkMatrix G W ψ E ^ 0) i i
    simp
  | @cons i j z h p ih =>
    have ht : 1 ∈ lengths (walkMatrix G W ψ E) i j := by
      change 0 < (walkMatrix G W ψ E ^ 1) i j
      rw [pow_one]
      exact passage W h hp hE
    rw [SimpleGraph.Walk.length_cons,add_comm]
    exact hs.concat ht ih

/-- The path criterion for the irreducibility of equation (26). -/
theorem walk_irreducible (hc : G.Connected) (he : IsEigenstate G W ψ E)
    (hp : ∀ i, 0 < ψ i) (hE : E < 0) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0) :
    Chain.Irreducible (walkMatrix G W ψ E) := by
  intro i j
  obtain ⟨p⟩ := hc.preconnected i j
  exact ⟨p.length,powered he hp hE hd p⟩

/-- Detailed balance includes both the diagonal and the zero entries. -/
theorem walk_reversible (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (hp : ∀ i, 0 < ψ i) (hE : E < 0) :
    Reversible (walkMatrix G W ψ E) (fun i => ψ i^2) := by
  intro i j
  rw [sq_mul_walkMatrix G hp hE.ne,sq_mul_walkMatrix G hp hE.ne,walkFlux_detailed_balance G]

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
