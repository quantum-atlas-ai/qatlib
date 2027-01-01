/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Strings
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Continuity

@[expose] public section

/-!
# Arbitrary placements of one- and two-qubit unitaries

Work wires begin in the zero state. A single-qubit operation may be
padded with an identity on any second wire. All ordered pairs of distinct
data or work wires are allowed, without a connectivity restriction.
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

/-- Two selected Boolean coordinates. -/
abbrev Pair := Bool × Bool

/-- One local matrix, including arbitrary continuous gate angles. -/
abbrev Local := Matrix Pair Pair ℂ

/-- Work bits first, followed by the same numbered data basis used by
the Lindblad generator. -/
abbrev Config (W A : Type) [Fintype W] := (A → Bool) × Fin (dim W)

/-- Read a placement in combined data/work coordinates. -/
def read (W A : Type) [Fintype W] [DecidableEq W] :
    Config W A ≃ (W ⊕ A → Bool) where
  toFun x := Sum.elim (fun i => decide (i ∈ (basis W).symm x.2)) x.1
  invFun y := (fun i => y (.inr i),basis W (Finset.univ.filter (fun i => y (.inl i))))
  left_inv x := by
    apply Prod.ext
    · rfl
    · simp
  right_inv y := by
    funext i
    cases i <;> simp

/-- The unaffected coordinates when the two addresses are p and q. -/
abbrev Rest {K : Type} (p q : K) := {i : K // i ≠ p ∧ i ≠ q}

/-- Separate the two chosen controls and retain every other coordinate. -/
def split {K : Type} [DecidableEq K] (p q : K) (hpq : p ≠ q) :
    (K → Bool) ≃ Pair × (Rest p q → Bool) where
  toFun x := ((x p,x q),fun i => x i)
  invFun y i := if h : i = p then y.1.1 else
    if k : i = q then y.1.2 else y.2 ⟨i,h,k⟩
  left_inv x := by
    funext i
    by_cases h : i = p
    · simp [h]
    · by_cases k : i = q
      · subst i; simp [h]
      · simp [h,k]
  right_inv y := by
    apply Prod.ext
    · simp [Ne.symm hpq]
    · funext i
      simp [i.property.1,i.property.2]

/-- Data/work address pair, local gate, and legality. -/
structure Step (W A : Type) where
  /-- First wire. -/
  p : W ⊕ A
  /-- Second wire. -/
  q : W ⊕ A
  /-- Distinct wires provide a two-qubit support. -/
  diff : p ≠ q
  /-- Matrix acting on the selected pair. -/
  gate : Local
  /-- Arbitrary unitary on those coordinates. -/
  legal : gate ∈ Matrix.unitaryGroup _ ℂ

namespace Step

variable (u : Step W A)

/-- Address chart of a selected pair. -/
def chart := (read W A).trans (split u.p u.q u.diff)

/-- Exact ordinary placement of the local gate. -/
def place : Matrix (Config W A) (Config W A) ℂ :=
  Matrix.reindex u.chart.symm u.chart.symm
    (u.gate ⊗ₖ (1 : Matrix (Rest u.p u.q → Bool) (Rest u.p u.q → Bool) ℂ))

theorem place_unitary : u.place ∈ Matrix.unitaryGroup _ ℂ :=
  unitaryGroup_reindex _ (Matrix.kronecker_mem_unitary u.legal (one_mem _))

/-- The entry vanishes if any unselected wire changes. -/
theorem place_entry (x y : Config W A) :
    u.place x y =
      u.gate (read W A x u.p,read W A x u.q) (read W A y u.p,read W A y u.q) *
      (if (fun i : Rest u.p u.q => read W A x i) =
          (fun i : Rest u.p u.q => read W A y i) then 1 else 0) := by
  rw [place,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rfl

end Step

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
