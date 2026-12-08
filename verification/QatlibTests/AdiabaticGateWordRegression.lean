/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdiabPower02.MainResults.GateWord

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabPower02.MainResults

open scoped Matrix.Norms.L2Operator

/-- A nonconstant one-bit cost gives noncommuting initial and final Hamiltonians. -/
private def bitCost (z : Reg 1) : ℝ := if z 0 then 1 else 0

example :
    (adiabaticGateWord bitCost bitCost 2 3 3).length = 12 ∧
      (∀ G ∈ adiabaticGateWord bitCost bitCost 2 3 3, G ∈ Matrix.unitaryGroup (Reg 1) ℂ) ∧
      ‖orderedEvolution (fun t => Complex.I •
          ((1 - t / 2) • initialHamiltonian bitCost + (t / 2) • costHamiltonian bitCost)) 0 2 -
        (adiabaticGateWord bitCost bitCost 2 3 3).prod‖ ≤
      (2 * ‖costHamiltonian bitCost - initialHamiltonian bitCost‖ +
        2 ^ 2 * ‖initialHamiltonian bitCost‖ * ‖costHamiltonian bitCost‖) / 3 := by
  exact ⟨adiabaticGateWord_length _ _ _ _ _, adiabaticGateWord_unitary _ _ _ _ _,
    adiabaticGateWord_error _ _ (by norm_num) (by decide)⟩

example :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ 25 ∧
      (adiabaticGateWord bitCost bitCost 2 r r).length = 4 * r ∧
      ‖orderedEvolution (fun t => Complex.I •
          ((1 - t / 2) • initialHamiltonian bitCost + (t / 2) • costHamiltonian bitCost)) 0 2 -
        (adiabaticGateWord bitCost bitCost 2 r r).prod‖ ≤ 1 / 2 := by
  have hcost (z : Reg 1) : |bitCost z| ≤ 1 := by
    unfold bitCost
    split <;> norm_num
  obtain ⟨r, hr, hstep, hlength, herr⟩ :=
    adiabaticGateWord_polynomial_budget (n := 1) (d := 1) bitCost bitCost
      (T := 2) (K := 1) (ε := 1 / 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using hcost) (by simpa using hcost)
  exact ⟨r, hr, by norm_num at hstep ⊢; exact_mod_cast hstep, hlength, herr⟩
