/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# First-quantized tensor Hamiltonian at order four

[Hastings2026Accelerating], Equation (1). This is the real matrix on the
full particle space before restriction to the symmetric subspace.
-/

@[expose] public section

namespace Qatlib.Concepts.QuarticBosons.QuarticHamilton

/-- Labels for the ordered particle registers in the full Hilbert space. -/
abbrev Basis (n bosons : Nat) := Fin bosons → Fin n

/-- Real order-four input coordinates in the order used by Equation (1). -/
abbrev Tensor (n : Nat) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Entry of one term acting on two distinct particle slots. -/
def localEntry {n bosons : Nat} (g : Tensor n) (i j : Fin bosons)
    (row col : Basis n bosons) : ℝ :=
  if i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → row k = col k then
    g (row i) (row j) (col i) (col j)
  else 0

/-- The sum over ordered active slots with the real transpose added, divided by two. -/
noncomputable def hamiltonian {n bosons : Nat} (g : Tensor n) (row col : Basis n bosons) : ℝ :=
  (∑ p : Fin bosons × Fin bosons,
    (localEntry g p.1 p.2 row col + localEntry g p.1 p.2 col row)) / 2

/-- The real Hamiltonian is symmetric, regardless of the tensor entries. -/
theorem hamiltonian_symmetric {n bosons : Nat} (g : Tensor n) (row col : Basis n bosons) :
    hamiltonian g row col = hamiltonian g col row := by
  unfold hamiltonian
  congr 1
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

/-- Each local term respects the additive decomposition into signal and noise. -/
theorem localEntry_add {n bosons : Nat} (g h : Tensor n) (i j : Fin bosons)
    (row col : Basis n bosons) :
    localEntry (fun a b c d => g a b c d + h a b c d) i j row col =
      localEntry g i j row col + localEntry h i j row col := by
  unfold localEntry
  split <;> simp

/-- The Hamiltonian of a sum is the sum of the two Hamiltonians. -/
theorem hamiltonian_add {n bosons : Nat} (g h : Tensor n) (row col : Basis n bosons) :
    hamiltonian (fun a b c d => g a b c d + h a b c d) row col =
      hamiltonian g row col + hamiltonian h row col := by
  unfold hamiltonian
  simp only [localEntry_add, add_add_add_comm, Finset.sum_add_distrib, add_div]

end Qatlib.Concepts.QuarticBosons.QuarticHamilton
