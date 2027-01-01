/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DriverStability
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DriverPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A robust lower bound on simulation error for the prescribed phase word

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator
open Set Filter
variable {n r k b : ℕ} {T δ ε a s t : ℝ}


namespace Driver

variable {h f : Reg n → ℝ}

/-- Every partial product on the right grid is unitary. -/
theorem word_unitary (h f : Reg n → ℝ) (r k : ℕ) :
    (adiabaticGateWord h f 1 r k).prod ∈ unitaryGroup (Reg n) ℂ := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [Gates.next]
    exact (unitaryGroup _ _).mul_mem (step_unitary h f r k) ih

/-- Hamiltonian perturbations of size 1/16 have a total phase-word cost
of at most 1/16, even for a large driver. -/
theorem sampled (h : Reg n → ℝ) (hf : ∀ x, |f x| ≤ 1/16) (hr : 0 < r) :
    ‖(adiabaticGateWord h f 1 r r).prod - (adiabaticGateWord h 0 1 r r).prod‖ ≤ 1/16 := by
  have he (k : ℕ) (hk : k ≤ r) :
      ‖(adiabaticGateWord h f 1 r k).prod - (adiabaticGateWord h 0 1 r k).prod‖ ≤
        (k:ℝ)*(1/r*(1/16)) := by
    induction k with
    | zero => simp [adiabaticGateWord]
    | succ k ih =>
      rw [Gates.next,Gates.next,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*_)]
      exact (Gates.multiply_error (step_unitary h 0 r k) (word_unitary h f r k)).trans
        (add_le_add (slice_error h hf hk) (ih (by omega)))
  exact (he r le_rfl).trans_eq (by
    rw [← mul_assoc,mul_one_div_cancel (by positivity : (r:ℝ) ≠ 0),one_mul])

/-- A nontrivial terminal cost can be retained while keeping a uniform
lower bound on the operator error for every offending step count. -/
theorem robust (hr : 0 < r) {x : Reg n} (hx : h x = 2*r)
    (hf : ∀ x, |f x| ≤ 1/16) :
    (5:ℝ)/6 ≤ ‖Gates.target h f 1 - (adiabaticGateWord h f 1 r r).prod‖ := by
  have h1 := dist_triangle (Gates.target h 0 1) (Gates.target h f 1)
    (adiabaticGateWord h 0 1 r r).prod
  have h2 := dist_triangle (Gates.target h f 1) (adiabaticGateWord h f 1 r r).prod
    (adiabaticGateWord h 0 1 r r).prod
  rw [dist_comm (Gates.target h 0 1) (Gates.target h f 1)] at h1
  simp only [dist_eq_norm] at h1 h2
  linarith only [h1,h2,obstruction hr hx,actual h hf,sampled h hf hr]

end Driver

end Qatlib.Papers.AdiabPower02.MainResults.Physical
