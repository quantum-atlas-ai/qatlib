/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DriverEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact clock error of right-endpoint sampling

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

/-- Partial accumulated duration for the driver alone, at total time one. -/
def accumulated (r k : ℕ) :=
  (k:ℝ)/r - (k:ℝ)*((k:ℝ)+1)/(2*(r:ℝ)^2)

/-- Sum one more right-endpoint coefficient. -/
theorem advance (hr : 0 < r) (k : ℕ) :
    accumulated r (k+1) = Gates.leftTime 1 r k + accumulated r k := by
  unfold accumulated Gates.leftTime
  push_cast
  field_simp
  ring

/-- The zero-cost Hamiltonian gives the identity for every step. -/
theorem idle (n : ℕ) (t : ℝ) :
    HamiltonianEvolution (costHamiltonian (0 : Reg n → ℝ)) t = 1 := by
  simp [HamiltonianEvolution,costHamiltonian]

/-- Exact product through any number of right-endpoint samples. -/
theorem partial_word (h : Reg n → ℝ) (hr : 0 < r) (k : ℕ) :
    (adiabaticGateWord h 0 1 r k).prod =
      HamiltonianEvolution (initialHamiltonian h) (accumulated r k) := by
  induction k with
  | zero => simp [adiabaticGateWord,accumulated]
  | succ k ih =>
    rw [Gates.next,ih,advance hr,hamiltonianEvolution_add]
    have he : Gates.step h 0 1 r k =
        HamiltonianEvolution (initialHamiltonian h) (Gates.leftTime 1 r k) := by
      rw [Gates.step,idle,mul_one,walsh,mul_assoc]
    rw [he]

/-- The discrete evolution misses exactly the duration 1/(2r). -/
theorem full_word (h : Reg n → ℝ) (hr : 0 < r) :
    (adiabaticGateWord h 0 1 r r).prod =
      HamiltonianEvolution (initialHamiltonian h) (1/2-1/(2*(r:ℝ))) := by
  rw [partial_word h hr]
  congr 1
  unfold accumulated
  field_simp
  ring

end Driver

end Qatlib.Papers.AdiabPower02.MainResults.Physical
