/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Position
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Activity

@[expose] public section

/-!
# Explicit qubit capacity for the retained words

Both the purifier address and the joint unitary label are represented
by low-weight words. There is one extra dilution qubit. The capacity
bound includes the identity, linear and quadratic terms of the list.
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

theorem small_card [Fintype A] [DecidableEq A] (z : A) (n h : ℕ) :
    Fintype.card (Small z n h) ≤ (n*Fintype.card A + 1)^h := by
  have hc := Fintype.card_le_of_injective _ (encode_injective (z := z) (n := n) (h := h))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod] using hc

/-- The elementary storage cost of the paired low-weight registers. -/
def bits (m q n h : ℕ) :=
  h*(2*Nat.clog 2 (n+1) + 3*Nat.clog 2 ((m+1)*(q+1))) + 1

/-- Low-weight purifier and joint-label registers for one compressed call. -/
abbrev Space (m q n h : ℕ) :=
  Tape (Small (none : Option (Fin m)) n h) (Small (bypass m q) n h) 1

private theorem card_pair (m q : ℕ) : (m+1)*(1+q+m*q^2) ≤ ((m+1)*(q+1))^2 := by
  simp only [sq]
  ring_nf
  omega

private theorem cardinal {d k n : ℕ} (h : d ≤ 2^k) (hd : 1 ≤ 2^k) :
    n*d+1 ≤ 2^(Nat.clog 2 (n+1)+k) := by
  rw [pow_add]
  refine (add_le_add (Nat.mul_le_mul_left n h) hd).trans ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _)

/-- Eq. (107) as a finite bound on the exact label dimension. -/
theorem space_card (m q n h : ℕ) : Fintype.card (Space m q n h) ≤ 2^(bits m q n h) := by
  let a := Nat.clog 2 (n+1)
  let b := Nat.clog 2 ((m+1)*(q+1))
  have h₁ : m+1 ≤ 2^b := (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)).trans
    (Nat.le_pow_clog one_lt_two _)
  have h₂ : (m+1)*(1+q+m*q^2) ≤ 2^(2*b) := by
    rw [mul_comm 2 b,pow_mul]
    exact (card_pair m q).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _)
  have hp := small_card (none : Option (Fin m)) n h
  have hj := small_card (bypass m q) n h
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,label_count] at hp hj
  have hc₁ := hp.trans (Nat.pow_le_pow_left (cardinal h₁ (one_le_pow₀ one_le_two)) _)
  have hc₂ := hj.trans (Nat.pow_le_pow_left (cardinal h₂ (one_le_pow₀ one_le_two)) _)
  simp only [Space,Tape,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,pow_one]
  refine (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hc₁ hc₂)).trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_succ]
  change 2^((a+b)*h+(a+2*b)*h+1) = 2^(h*(2*a+3*b)+1)
  ring_nf

/-- A lossless embedding of all labels into the stated qubit count. -/
theorem qubit_capacity (m q n h : ℕ) :
    Nonempty (Space m q n h ↪ Fin (2^(bits m q n h))) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  exact space_card _ _ _ _

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
