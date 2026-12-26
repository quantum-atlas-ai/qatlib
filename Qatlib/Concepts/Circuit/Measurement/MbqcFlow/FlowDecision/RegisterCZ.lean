/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Controlled Z on a Boolean register

The register matrix is diagonal and symmetric in the two endpoints.
It acts as a single Z when both indices name the same wire. An architecture
may separately require distinct endpoints.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.MbqcFlow.FlowDecision

/-- The diagonal register gate with phase minus one when the bits at `i` and `j` are both true
and phase one otherwise. -/
noncomputable def networkCzGateB {n : ℕ} (i j : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal fun x => if x i && x j then (-1 : ℂ) else 1

/-- The register-indexed controlled-Z phase gate is unitary for any pair of wire indices. -/
theorem networkCzGateB_unitary {n : ℕ} (i j : Fin n) :
    networkCzGateB i j ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  unfold networkCzGateB
  refine diagonal_mem_unitaryGroup _ fun x => ?_
  cases x i <;> cases x j <;> simp

/-- Exchanging the two endpoints leaves the register-indexed controlled-Z gate unchanged. -/
theorem networkCzGateB_comm {n : ℕ} (i j : Fin n) :
    networkCzGateB i j = networkCzGateB j i := by
  ext x y
  simp only [networkCzGateB, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Bool.and_comm]
  · rw [ite_eq_right hxy, ite_eq_right hxy]

end Qatlib.Concepts.MbqcFlow.FlowDecision
