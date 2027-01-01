/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Implementation

@[expose] public section

/-!
# Full-table preprocessing from position and value requests

Read every slot once. A reply either names a column and value or codes
padding. The subsequent description is determined by the resulting
transcript alone. This procedure can be exponential in the qubit count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

/-- One row of the oracle returns both a position and its value. -/
abbrev Entries (D d : ℕ) := Fin D → Fin d → Option (Fin D × ℂ)

/-- The non-padding responses are exactly the nonzero entries.
Repeated identical replies have no effect. -/
def Reports (R : Entries D d) (A : Operator D) : Prop :=
  ∀ i j z, (∃ k, R i k = some (j,z)) ↔ A i j ≠ 0 ∧ z = A i j

/-- The sparse input promise supplies such a padded layout. -/
theorem layout (hs : Sparse d A) : ∃ R : Entries D d, Reports R A := by
  let e := (slots hs).row
  let val (i : Fin D) (x : {j // A i j ≠ 0}) := some (x.1,A i x.1)
  let R : Entries D d := fun i => Function.extend (e i) (val i) (fun _ => none)
  have hv (i : Fin D) (x : {j // A i j ≠ 0}) :
      R i (e i x) = some (x.1,A i x.1) :=
    (e i).injective.extend_apply _ _ _
  refine ⟨R,?_⟩
  intro i j z
  constructor
  · rintro ⟨k,hk⟩
    by_cases h : ∃ x, e i x = k
    · obtain ⟨x,rfl⟩ := h
      rw [hv] at hk
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hk)
      exact ⟨x.2,rfl⟩
    · rw [show R i k = none from Function.extend_apply' _ _ _ h] at hk
      contradiction
  · rintro ⟨h,rfl⟩
    exact ⟨e i ⟨j,h⟩,hv i ⟨j,h⟩⟩

theorem Reports.unique {R : Entries D d} {B : Operator D}
    (ha : Reports R A) (hb : Reports R B) : A = B := by
  ext i j
  by_cases h : A i j = 0
  · by_cases h' : B i j = 0
    · exact h.trans h'.symm
    · exact ((ha i j _).mp ((hb i j _).mpr ⟨h',rfl⟩)).1.elim h
  · exact ((hb i j _).mp ((ha i j _).mpr ⟨h,rfl⟩)).2

/-- A Hamiltonian label or a jump label, a row and a slot. -/
abbrev Address (D m d : ℕ) := Option (Fin m) × Fin D × Fin d

/-- Value-position calls made before the precomputed simulation. -/
def requests (D m d : ℕ) := (m+1)*D*d

/-- An explicit enumeration visits the whole domain once. -/
def visit (D m d : ℕ) : Fin (requests D m d) ≃ Address D m d :=
  Fintype.equivOfCardEq (by simp [Address,requests,mul_assoc])

/-- The complete response string, supplied in the order of the queries. -/
abbrev Transcript (D m d : ℕ) := Fin (requests D m d) → Option (Fin D × ℂ)

def record (R : Option (Fin m) → Entries D d) : Transcript D m d :=
  fun i => R (visit D m d i).1 (visit D m d i).2.1 (visit D m d i).2.2

def retrieve (Y : Transcript D m d) (j : Option (Fin m)) : Entries D d :=
  fun i k => Y ((visit D m d).symm (j,i,k))

theorem retrieve_record (R : Option (Fin m) → Entries D d) : retrieve (record R) = R := by
  funext j i k
  simp [retrieve,record]

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
