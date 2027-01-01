/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CleanWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The data-register Hadamard as a sequence of one-wire gates

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open scoped Kronecker

/-- Exactly one Hadamard on each data bit, in order. -/
def transform (n m : ℕ) : List (Gate n m) :=
  (List.finRange n).map Gate.had

/-- Extend a sequence of one-wire Hadamards without changing the action. -/
theorem partial_transform (m : ℕ) (p : List (Fin n)) :
    execute (m := m) (p.map Gate.had) = extend m (localProgramMatrix (p.map LocalQFTGate.h)) := by
  induction p with
  | nil => exact one_kronecker_one.symm
  | cons i p ih =>
    simp only [List.map_cons,execute,ih,matrix,localProgramMatrix,extend]
    rw [← mul_kronecker_mul,one_mul]

/-- The n-gate implementation is exact. -/
theorem transform_spec (n m : ℕ) :
    (transform n m).length = n ∧ Clean (transform n m) (HadamardN n) := by
  refine ⟨by simp [transform],?_⟩
  rw [Clean,transform,partial_transform,← localHadamard,localProgramMatrix_localHadamard]
  exact extend_embed _ _

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
