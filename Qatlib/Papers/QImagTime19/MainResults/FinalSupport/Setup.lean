/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ProductClustering

@[expose] public section

/-!
# Sites and one-qubit marginals for a terminal approximation

For the local output condition of arXiv:1901.07653v3, Equation (38),
measure support by the number of physical qubits. A one-site state is
indexed by Bool. No ancillary register is included in the marginal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

variable {N m : ℕ}

/-- All physical sites touched by at least one input term. -/
def active (S : Fin m → Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.biUnion S

/-- Membership has a witness in the original list of terms. -/
theorem mem_active {S : Fin m → Finset (Fin N)} {i : Fin N} :
    i ∈ active S ↔ ∃ j, i ∈ S j := by
  simp [active]

/-- The bit string on a singleton register is determined by its one bit. -/
def oneSite (i : Fin N) : (({i} : Finset (Fin N)) → Bool) ≃ Bool where
  toFun x := x ⟨i,Finset.mem_singleton_self _⟩
  invFun b := fun _ => b
  left_inv x := by
    funext j
    exact congrArg x (Subtype.ext (Finset.mem_singleton.mp j.property).symm)
  right_inv _ := rfl

/-- Reindex the actual one-site marginal by the physical qubit value. -/
def qubit (ψ : State (Bits N)) (i : Fin N) : Matrix Bool Bool ℂ :=
  (LatticeSupport.marginal {i} ψ).submatrix (oneSite i).symm (oneSite i).symm

/-- Some unit vector captures all but η of the one-site probability. -/
def PureEnough (η : ℝ) (ψ : State (Bits N)) (i : Fin N) : Prop :=
  ∃ u : State Bool, ‖u‖ = 1 ∧ 1 - η ≤ (inner ℂ u (act (qubit ψ i) u)).re

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
