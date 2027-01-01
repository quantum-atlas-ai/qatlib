/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Grid
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Program

@[expose] public section

/-!
# Whole-circuit stability of the finite descriptions

A collision forces the same wire addresses at every step. The local
matrix error is invariant under wire reassociation and accumulates at
most linearly along the unitary product.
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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Concepts.BlockEncoding.Encoding

/-- A code for a placed two-qubit gate. -/
abbrev Description (W A : Type) (k : ℕ) := (W ⊕ A) × (W ⊕ A) × Grid k

def Step.describe (u : Step W A) (k : ℕ) : Description W A k :=
  (u.p,u.q,grid k u.gate u.legal)

theorem description_close {k : ℕ} (hk : 0 < k) {u v : Step W A}
    (h : u.describe k = v.describe k) : ‖u.place-v.place‖ ≤ 32/k := by
  rcases u with ⟨p,q,hpq,U,hU⟩
  rcases v with ⟨p',q',hpq',V,hV⟩
  simp only [Step.describe,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,h⟩ := h
  let e := (Step.chart (⟨p,q,hpq,U,hU⟩ : Step W A)).symm
  let I := (1 : Matrix (Rest p q → Bool) (Rest p q → Bool) ℂ)
  change ‖relabelGate e (U ⊗ₖ I) - relabelGate e (V ⊗ₖ I)‖ ≤ _
  rw [l2_norm_relabelGate_sub,kronecker_sub_left,l2_norm_kronecker]
  exact (mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le).trans (grid_close (hu := hU) (hv := hV) hk h)

theorem matrix_close {k : ℕ} (hk : 0 < k) {u v : Program W A g}
    (h : ∀ i, (u i).describe k = (v i).describe k) :
    ‖matrix u - matrix v‖ ≤ g*(32/(k:ℝ)) := by
  induction g with
  | zero => simp [matrix]
  | succ g ih =>
    let a := fun i : Fin g => u i.succ
    let b := fun i : Fin g => v i.succ
    have h₁ := description_close hk (h 0)
    have h₂ := ih (u := a) (v := b) (fun i => h i.succ)
    have h₃ := l2_norm_unitary_le_one (matrix_unitary a)
    have h₄ := l2_norm_unitary_le_one (v 0).place_unitary
    change ‖(u 0).place * matrix a - (v 0).place * matrix b‖ ≤ _
    have hx := (mul_le_of_le_one_right (norm_nonneg ((u 0).place - (v 0).place)) h₃).trans h₁
    have hy := (mul_le_of_le_one_left (norm_nonneg (matrix a - matrix b)) h₄).trans h₂
    refine ((l2_norm_mul_sub_mul_le _ _ _ _).trans (add_le_add hx hy)).trans_eq ?_
    push_cast
    ring

theorem clean_close {k : ℕ} (hk : 0 < k) {u v : Program W A g}
    (h : ∀ i, (u i).describe k = (v i).describe k) :
    ‖clean u - clean v‖ ≤ g*(32/(k:ℝ)) := by
  rw [clean,clean,← Matrix.sub_mul]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (IsIsometry.norm_le_one
      (encodingFiber_isIsometry _)))).trans (matrix_close hk h)

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
