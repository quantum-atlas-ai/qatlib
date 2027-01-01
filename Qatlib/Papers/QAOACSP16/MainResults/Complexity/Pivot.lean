/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Control

@[expose] public section

/-!
# Parity phases by controlled flips around a single rotation

Each additional variable is incorporated by a two-wire
conjugation. No extra qubit is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix PredicateFour.CSPFamily PredicateFour.Typicality
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [DecidableEq V] {c t : V} {S : Finset V}

/-- The controlled permutation inserts the missing sign in the parity. -/
theorem parity [Fintype V] (hc : c ∉ S) (ht : t ∈ S) (x : V → Bool) :
    charFun S (toggleIf c t x) = charFun (insert c S) x := by
  have he : charFun S (toggle t x) = -charFun S x := by
    exact (charFun_flipAt S x t).trans (ite_eq_left ht)
  have hi : charFun (insert c S) x = sgn (x c) * charFun S x :=
    Finset.prod_insert hc
  rw [toggleIf,hi]
  cases x c <;> simp [he]

variable [Fintype V] (a γ : ℝ)

/-- Diagonal phase with eigenvalue exp(−iγaχₛ) on a string. -/
def phase (S : Finset V) := evolve γ (driver fun x => a * charFun S x)

/-- Exact matrix identity, for an arbitrary signed angle. -/
theorem insert_phase (hc : c ∉ S) (ht : t ∈ S) :
    control c t * (phase a γ S * control c t) = phase a γ (insert c S) := by
  have hct : c ≠ t := fun h => hc (h ▸ ht)
  ext x y
  rw [control_mul,phase,phase,evolve_driver,evolve_driver,Matrix.diagonal_mul,
    parity hc ht,control,Matrix.of_apply,inverse _ _ hct,Matrix.diagonal_apply]
  split <;> simp

/-- A singleton character rotation requires one exact one-site gate. -/
theorem pivot (t : V) :
    Implements {t} [.gate (phase a γ {t})] (phase a γ {t}) 1 := by
  let f (x : V → Bool) := a * charFun {t} x
  have ha : ActsOn {t} (driver f) := by
    intro u hu
    refine ⟨?_,diagonal_comm _ _⟩
    have ht : t ≠ u := fun h => hu (by simp [h])
    have he (x : V → Bool) : f (toggle u x) = f x := by
      simp [f,toggle,ht,charFun]
    change bitX u * driver f = driver f * bitX u
    ext x y
    rw [driver,Matrix.mul_diagonal,Matrix.diagonal_mul,bitX,Matrix.of_apply]
    split
    · next h => subst y;simp [he]
    · simp
  exact Implements.single (evolve_unitary _ (driver_hermitian f))
    ⟨_,Finset.Subset.refl _,by simp,ha.evolution γ⟩

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
