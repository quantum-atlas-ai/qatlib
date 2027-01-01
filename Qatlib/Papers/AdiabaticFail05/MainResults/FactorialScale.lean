/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.ScrambledDistance
import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.TimeOrderedConsumers
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A four-dimensional test of the factorial in Lemma 1

Equation (15) of [FarhiGoldstoneGutmannNagaj2008] uses `N!`. The older
integration lemma `lemma1_permutation_distance` requires a smaller
derivative bound with `√(N!)`. This example shows why its stronger
hypothesis cannot be dropped when applying it to an actual experiment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.FactorialScale

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Concepts.LchsSimulation.TimeOrdered

/-- Four labels with unit cost everywhere except at the minimum. -/
def cost (i : Fin 4) : ℝ := if i = 0 then 0 else 1

/-- A zero driver, constant unit schedule and the same uniform input
for every permutation. -/
def state (π : Equiv.Perm (Fin 4)) : ℝ → QState (Fin 4) :=
  evolve (scrambledHamiltonian (fun _ => 0) (fun _ => 1) cost π) (Uniform (Fin 4))

private theorem final_state (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    state π Real.pi i = if i = π 0 then 1/2 else -1/2 := by
  have hH : scrambledHamiltonian (fun _ => 0) (fun _ => 1) cost π =
      fun _ => scrambledCost cost π := by
    funext t
    simp [scrambledHamiltonian]
  have hi : π.symm i = 0 ↔ i = π 0 := π.symm_apply_eq
  have hs : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [neg_mul, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [state, hH, evolve, orderedEvolution_constant_hamiltonian, sub_zero,
    HamiltonianEvolution, scrambledCost, ← diagonal_smul, exp_diagonal, Pi.exp_def,
    Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, cost, hi, Uniform,
    Fintype.card_fin]
  rw [neg_mul] at he
  split <;> norm_num [hs, he]

private theorem pair (π : Equiv.Perm (Fin 4)) (a : Fin 4) (ha : a ≠ 0) :
    nrmSq (state π Real.pi - state (π * Equiv.swap 0 a) Real.pi) = 2 := by
  have hp : π a ≠ π 0 := π.injective.ne ha
  have h (i : Fin 4) : ‖(state π Real.pi - state (π * Equiv.swap 0 a) Real.pi) i‖^2 =
      (if i = π 0 then (1:ℝ) else 0) + (if i = π a then 1 else 0) := by
    rw [Pi.sub_apply, final_state, final_state, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    by_cases hi : i = π 0
    · rw [ite_eq_left hi, ite_eq_right (show i ≠ π a from hi ▸ hp.symm),
        show (1:ℂ)/2 - -1/2 = 1 by ring]
      norm_num [hi, hp.symm]
    by_cases hj : i = π a
    · rw [ite_eq_right hi, ite_eq_left hj, show (-1:ℂ)/2 - 1/2 = -1 by ring]
      norm_num [hi, hj, hp]
    simp [hi, hj]
  unfold nrmSq
  simp_rw [h, Finset.sum_add_distrib]
  norm_num

/-- Actual endpoint violating the attempted `√(N!)` replacement in
Eq. (15). The original factorial bound applies to this same experiment. -/
theorem four_labels :
    cost 0 = 0 ∧ (∀ a, a ≠ 0 → 0 < cost a) ∧ rmsCost cost = 1 ∧
      Normalized (Uniform (Fin 4)) ∧
      (∀ π, state π 0 = Uniform (Fin 4) ∧
        Evolves (scrambledHamiltonian (fun _ => 0) (fun _ => 1) cost π) (state π) Real.pi) ∧
      orderedDistance (fun π => state π Real.pi) = 144 ∧
      4 * rmsCost cost * Real.pi * Real.sqrt (Nat.factorial 4) * Real.sqrt (4-1:ℝ) <
        orderedDistance (fun π => state π Real.pi) := by
  have hr : rmsCost cost = 1 := by
    norm_num [rmsCost, cost, Fin.sum_univ_succ]
  have hdist : orderedDistance (fun π => state π Real.pi) = 144 := by
    rw [orderedDistance_nontrivial]
    have hs (π : Equiv.Perm (Fin 4)) :
        ∑ a ∈ Finset.univ.erase (0 : Fin 4),
          nrmSq (state π Real.pi - state (π * Equiv.swap 0 a) Real.pi) = 6 := by
      have he := Finset.sum_congr (s₂ := Finset.univ.erase (0 : Fin 4)) rfl
        (fun a ha => pair π a (Finset.ne_of_mem_erase ha))
      exact he.trans (by simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 4))]; norm_num)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  refine ⟨by simp [cost], fun a ha => by simp [cost, ha], hr,
    normalized_uniform Fintype.card_pos, fun π => ⟨evolve_zero _ _,
      scrambled_evolve_solves continuous_const continuous_const cost _ _ π⟩, hdist, ?_⟩
  have hs : Real.sqrt (Nat.factorial 4 : ℝ) * Real.sqrt (4-1:ℝ) < 9 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_lt' (by norm_num)]
    norm_num [Nat.factorial]
  rw [hr, hdist, mul_one, mul_assoc (4 * Real.pi)]
  exact (mul_lt_mul_of_pos_left hs (by positivity : 0 < 4 * Real.pi)).trans
    (by linarith only [Real.pi_lt_four])

end Qatlib.Papers.AdiabaticFail05.MainResults.FactorialScale
