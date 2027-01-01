/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Packing

@[expose] public section

/-!
# An explicit exponential lower bound on the number of local gates

A circuit with g gates needs at most 2g distinct work-wire names.
Under that naming convention a uniform budget for the family must obey
2ⁿ ≤ (548+66n)g.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem address_bound (hg : g ≤ 2^n) : n+1+2*g ≤ 2^(2+n) := by
  have hh : n < 2^n := Nat.lt_two_pow_self
  rw [pow_add,show (2:ℕ)^2 = 4 by decide]
  omega

theorem bin_bound (hg : g ≤ 2^n) : 2 * resolution n g + 1 ≤ 2^(17+2*n) := by
  have hp : 1 ≤ 2^n := one_le_pow₀ one_le_two
  have h₂ : g+1 ≤ 2*2^n := by omega
  have ha : 1 ≤ (2^n)^2 := one_le_pow₀ hp
  rw [pow_add,mul_comm 2 n,pow_mul,show (2:ℕ)^17 = 131072 by decide]
  unfold resolution
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h₂)) ha).trans ?_
  rw [show 2 * (16384 * 2^n * (2 * 2^n)) + (2^n)^2 = 65537*(2^n)^2 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem budget_power (hg : g ≤ 2^n) :
    (n+1+2*g)^2 * (2*resolution n g + 1)^32 ≤ 2^(548+66*n) := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (address_bound hg) 2)
    (Nat.pow_le_pow_left (bin_bound hg) 32)).trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

/-- Every family of length-g circuits using a common register of 2g
work qubits must pay exponentially many one- or two-qubit gates. -/
theorem fixed_bound (u : Table n → Program (Sites n) (Fin (2*g)) g)
    (h : ∀ f, finiteDiamondNorm ((realize (u f)).map - target f) ≤
      ENNReal.ofReal (accuracy n)) :
    2^n ≤ (548+66*n)*g := by
  by_cases hg : g ≤ 2^n
  · have hp := packing u h
    rw [Fintype.card_fin] at hp
    have hb := hp.trans (Nat.pow_le_pow_left (budget_power hg) g)
    rw [← pow_mul] at hb
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp hb
  · exact (le_of_not_ge hg).trans (Nat.le_mul_of_pos_left _ (by omega))

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
