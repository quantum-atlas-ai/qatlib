/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Fresh

@[expose] public section

/-!
# A coherent word of fresh ancillary registers

Each occurrence acts on the common system and a new ancillary register.
Its accepted column is the ordered Kraus product with zero padding.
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

/-- Rotate the new auxiliary into the zeroth position of a word. -/
def pack (A : Type) (D n : ℕ) :
    (A × (Fin n → A)) × Fin D ≃ (Fin (n+1) → A) × Fin D :=
  Equiv.prodCongr (Fin.consEquiv (fun _ => A)) (Equiv.refl _)

/-- Accept if and only if every label is accepted. -/
def all (ok : A → Bool) : {n : ℕ} → (Fin n → A) → Bool
  | 0, _ => true
  | n+1, a => ok (a 0) && all ok (fun i : Fin n => a i.succ)

variable [Fintype A] [DecidableEq A]

/-- The unitary using n independent copies of the auxiliary register. -/
def series (U : Gate A D) : (n : ℕ) → Gate (Fin n → A) D
  | 0 => 1
  | n+1 => Matrix.reindex (pack A D n) (pack A D n) (fresh U (series U n))

theorem series_unitary {U : Gate A D} (h : U ∈ Matrix.unitaryGroup _ ℂ) (n : ℕ) :
    series U n ∈ Matrix.unitaryGroup _ ℂ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact unitaryGroup_reindex _ (fresh_unitary h ih)

theorem series_branch (U : Gate A D) (z : A) (ok : A → Bool) {n : ℕ} (a : Fin n → A) :
    branch (series U n) (fun _ => z) (all ok) a = word (branch U z ok) a := by
  induction n with
  | zero =>
    ext i j
    simp [word,branch,all,entry,series,Matrix.one_apply,
      Subsingleton.elim a (fun _ : Fin 0 => z)]
  | succ n ih =>
    let b := fun i : Fin n => a i.succ
    have he : branch (series U (n+1)) (fun _ => z) (all ok) a =
        branch (fresh U (series U n)) (z,fun _ => z)
          (fun p => ok p.1 && all ok p.2) (a 0,b) := by
      rfl
    rw [he,fresh_branch,ih,word]

/-- A uniform scalar on the one-step branches becomes its nth power. -/
theorem series_scaled (U : Gate A D) (z : A) (ok : A → Bool) (c : ℂ)
    (K : A → Operator D) (h : ∀ a, branch U z ok a = c • K a)
    {n : ℕ} (a : Fin n → A) :
    branch (series U n) (fun _ => z) (all ok) a = c^n • word K a := by
  rw [series_branch]
  induction n with
  | zero => rw [word,word,pow_zero,one_smul]
  | succ n ih =>
    simp only [word,ih,h,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
