/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Lemma

@[expose] public section

/-!
# Two consecutive circuits on fresh auxiliaries

The composition explicitly places the two unitary matrices on separate
auxiliaries and a common system. No intermediate measurement or state
reset is used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

/-- Full system matrix with an ancillary register A. -/
abbrev Gate (A : Type) (D : ℕ) := Matrix (A × Fin D) (A × Fin D) ℂ

/-- System operator between two ancillary labels. -/
def entry (U : Gate A D) (a b : A) : Operator D := fun i j => U (a,i) (b,j)

/-- Matrix contribution from one accepted auxiliary outcome. -/
def branch (U : Gate A D) (z : A) (ok : A → Bool) (a : A) : Operator D :=
  if ok a then entry U a z else 0

/-- A wire permutation placing B after A and before the data. -/
def second (A B : Type) (D : ℕ) : B × (A × Fin D) ≃ (A × B) × Fin D :=
  ⟨fun p => ((p.2.1,p.1),p.2.2),fun p => (p.1.2,(p.1.1,p.2)),fun _ => rfl,fun _ => rfl⟩

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- First apply U with A, then V with B. -/
def fresh (U : Gate A D) (V : Gate B D) : Gate (A × B) D :=
  let e := (Equiv.prodAssoc A B (Fin D)).symm
  let f := second A B D
  Matrix.reindex e e ((1 : Matrix A A ℂ) ⊗ₖ V) *
    Matrix.reindex f f ((1 : Matrix B B ℂ) ⊗ₖ U)

theorem fresh_unitary {U : Gate A D} {V : Gate B D}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (hV : V ∈ Matrix.unitaryGroup _ ℂ) :
    fresh U V ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (unitaryGroup_reindex _ (Matrix.kronecker_mem_unitary (one_mem _) hV))
    (unitaryGroup_reindex _ (Matrix.kronecker_mem_unitary (one_mem _) hU))

theorem fresh_entry (U : Gate A D) (V : Gate B D) (a c : A) (b d : B) :
    entry (fresh U V) (a,b) (c,d) = entry V b d * entry U a c := by
  ext i j
  change (fresh U V) ((a,b),i) ((c,d),j) = _
  rw [fresh,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · simp [entry,Matrix.mul_apply,second,Matrix.kroneckerMap_apply]
    · intro x _ hx
      simp [second,Matrix.kroneckerMap_apply,hx]
    · simp
  · intro x _ hx
    simp [second,Matrix.kroneckerMap_apply,Matrix.one_apply,Ne.symm hx]
  · simp

theorem fresh_branch (U : Gate A D) (V : Gate B D) (z : A) (w : B)
    (ok : A → Bool) (accept : B → Bool) (a : A) (b : B) :
    branch (fresh U V) (z,w) (fun p => ok p.1 && accept p.2) (a,b) =
      branch V w accept b * branch U z ok a := by
  cases ha : ok a <;> cases hb : accept b <;>
    simp [branch,ha,hb,fresh_entry]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
