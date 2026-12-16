/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

@[expose] public section

/-!
# Two-register SWAP test state

The declaration names are retained for downstream consumers.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.StateHSP24.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- The **SWAP** operator on two `d`-dimensional registers:
`SWAP |i⟩ ⊗ |j⟩ = |j⟩ ⊗ |i⟩` (Definition 9 of the paper). -/
def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Entry form of `SWAP`: the only nonzero entries swap the two indices. -/
theorem swapOp_apply (d : ℕ) (i j k l : Fin d) :
    swapOp d (i, j) (k, l) = if i = l ∧ j = k then 1 else 0 := rfl

/-- The action of `SWAP` on a two-register state: `(SWAP ψ)(i,j) = ψ(j,i)`. -/
theorem swapOp_mulVec_apply (d : ℕ) (ψ : QState (Fin d × Fin d)) (i j : Fin d) :
    (swapOp d *ᵥ ψ) (i, j) = ψ (j, i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [swapOp]
    · intro y _ hy
      by_cases h : i = y
      · exact absurd h.symm hy
      · simp [swapOp, h]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro x _ hx
    by_cases h : j = x
    · exact absurd h.symm hx
    · simp [swapOp, h]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The state after the swap-test circuit (ancilla appended in `|+⟩`, controlled
`SWAP`, Hadamard on the ancilla) applied to a two-register state `ψ`.  The first
index is the ancilla outcome and the second the two-register state. -/
def swapTestState (d : ℕ) (ψ : QState (Fin d × Fin d)) : QState (Fin 2 × (Fin d × Fin d)) :=
  fun p => if p.1 = 0 then (ψ p.2 + (swapOp d *ᵥ ψ) p.2) / 2
           else (ψ p.2 - (swapOp d *ᵥ ψ) p.2) / 2

end Qatlib.Papers.StateHSP24.MainResults
