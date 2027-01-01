/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Address

@[expose] public section

/-!
# Polynomial gate counts for the actual short-step row circuit

The polynomial bound here includes loading all table amplitudes and
phases for the chosen encoding. It concerns a single complete row call.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP


theorem width_bound (a : ℕ) : width a ≤ a+2 := by
  have h : Nat.clog 2 a ≤ a := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=a)).le
  unfold width
  omega

theorem binary_size (a : ℕ) : 2 ^ width a ≤ 8 * (a+1) := by
  rw [width,pow_add]
  by_cases ha : 1 < a
  · have hc := Nat.pow_pred_clog_lt_self one_lt_two ha
    rw [Nat.pred_eq_sub_one] at hc
    have hp := Nat.clog_pos one_lt_two ha
    have he : 2 ^ Nat.clog 2 a = 2^(Nat.clog 2 a-1)*2 := by
      simpa only [Nat.sub_add_cancel hp] using (pow_succ 2 (Nat.clog 2 a-1))
    rw [he]
    omega
  · rw [Nat.clog_of_right_le_one (le_of_not_gt ha)]
    omega

/-- A polynomial in the number of addresses. -/
def tableBound (a : ℕ) := 768*(a+4)^3 * (16*(a+1))^2

theorem dense_bound {a k : ℕ} (h : k ≤ width a+1) : denseCost k ≤ tableBound a := by
  have hw := width_bound a
  have hp : 2^k ≤ 16*(a+1) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_
    rw [pow_succ]
    have := binary_size a
    omega
  rw [denseCost,tableBound,show 4^k = (2^k)^2 by rw [←pow_mul,mul_comm,pow_mul]; norm_num]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left hp _)

/-- Per-row polynomial for data width n and a joint control labels. -/
def polynomial (n a : ℕ) := (4+n)*tableBound a

theorem row_bound (n a : ℕ) : rowCost n (width a) ≤ polynomial n a := by
  rw [rowCost,polynomial,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (dense_bound (Nat.le_succ _)))
    (Nat.mul_le_mul_left _ (dense_bound le_rfl))

set_option synthInstance.maxSize 4096 in
/-- No bound on time is needed for this elementary row implementation.
It holds for every injection of the indicated width. -/
theorem polynomial_step (d : Fin D ≃ Reg n) (L : Lists D m q)
    (h : ProductLists d L) {t : ℝ} (ht : 0 ≤ t)
    (e : Option (Fin m) × Label m q ↪ Reg (width (labels m q))) :
    Compiles (pair e d.toEmbedding) ((L.rows t).circuit none (zeroLabel m q))
      (polynomial n (labels m q)) ∧
    Compiles (pair e d.toEmbedding) ((L.rows t).circuit none (zeroLabel m q))ᴴ
      (polynomial n (labels m q)) := by
  obtain ⟨h₁,h₂⟩ := compile_step d e (width_pos _) L h ht
  exact ⟨h₁.increase _ (row_bound _ _),h₂.increase _ (row_bound _ _)⟩

end Qatlib.Papers.LindbladSim16.MainResults.Native
