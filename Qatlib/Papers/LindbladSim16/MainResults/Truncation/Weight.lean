/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Resources

@[expose] public section

/-!
# The support of a finite label word

The distinguished label is the bypass operation. Counting its complement
also covers unused padded labels and words with no active entry.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable [DecidableEq A]

/-- One for a nontrivial local label and zero on the bypass label. -/
def bit (z a : A) : ℕ := if a = z then 0 else 1

/-- Hamming weight relative to the bypass label. -/
def count (z : A) (a : Fin n → A) := ∑ i, bit z (a i)

/-- The low-weight register used for the compressed implementation. -/
abbrev Small (z : A) (n h : ℕ) := {a : Fin n → A // count z a ≤ h}

/-- All bypass labels. This is present for every cutoff, even h=0. -/
def vacant (z : A) (n h : ℕ) : Small z n h :=
  ⟨fun _ => z,by simp [count,bit]⟩

theorem count_succ (z : A) (a : Fin (n+1) → A) :
    count z a = bit z (a 0) + count z (fun i : Fin n => a i.succ) := by
  rw [count,Fin.sum_univ_succ]
  rfl

theorem count_support (z : A) (a : Fin n → A) :
    count z a = (Finset.univ.filter fun i => a i ≠ z).card := by
  rw [count,Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : a i = z <;> simp [bit,h]

theorem fst_count [DecidableEq J] (z : J × A) (a : Fin n → J × A) :
    count z.1 (fun i => (a i).1) ≤ count z a := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : a i = z
  · simp [h,bit]
  · by_cases h₁ : (a i).1 = z.1 <;> simp [bit,h,h₁]

/-- The compressed purifier address carried by a label word. -/
def address [DecidableEq J] {z : J × A} (a : Small z n h) : Small z.1 n h :=
  ⟨fun i => (a.val i).1,(fst_count _ _).trans a.property⟩

/-- Extending a sum over low-weight words by zero over all words. -/
theorem sum_small [Fintype A] {M : Type} [AddCommMonoid M]
    (z : A) (h : ℕ) (f : (Fin n → A) → M) :
    (∑ a : Small z n h, f a.val) =
      ∑ a, if count z a ≤ h then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun a => by simp) f).symm

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
