/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideCopies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching the grid scale to a prescribed common coefficient

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}


namespace TwoSides

/-- Choose a finite precision from the public coefficient γ and entry bound B.
A factor of two suffices to make the grid step exactly 2γ. -/
theorem adjust {B : ℝ} (hg : 0 < γ) (hb : γ ≤ B) :
    ∃ l : ℕ, ∃ M : ℝ, B ≤ M ∧ M ≤ 2*B ∧ unit M l = γ ∧
      (2:ℝ)^l ≤ B/γ := by
  have h : ∃ l : ℕ, B ≤ (2*γ)*2^l := by
    let l := ⌈B/(2*γ)⌉₊
    refine ⟨l,?_⟩
    rw [mul_comm,←div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=l)).le)
  let l := Nat.find h
  have hl : B ≤ (2*γ)*2^l := Nat.find_spec h
  have hu : (2*γ)*2^l ≤ 2*B := by
    cases he : l with
    | zero => rw [pow_zero,mul_one]; linarith
    | succ a =>
      have ha : ¬B ≤ (2*γ)*2^a := Nat.find_min h (show a < l by omega)
      rw [pow_succ]
      linarith
  refine ⟨l,2*γ*2^l,hl,hu,?_,?_⟩
  · rw [unit,DyadicValue.step,mul_div_cancel_right₀ _ (by positivity)]
    ring
  · rw [le_div_iff₀ hg]
    linarith

/-- In the active range the number of equal terms carries no address-length factor. -/
theorem count_bound (d l : ℕ) {M B : ℝ} (hg : 0 < γ) (h : unit M l = γ) (hu : M ≤ 2*B) :
    (length d l:ℝ) ≤ 8*d^2*B/γ := by
  rw [le_div_iff₀ hg]
  have he : M = 2*γ*2^l := by
    rw [←h,unit,DyadicValue.step]
    field_simp
  rw [length_eq]
  have hc : ((2^(l+1)-1:ℕ):ℝ) ≤ ((2^(l+1):ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  push_cast at hc ⊢
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 4*d^2)) hg.le).trans ?_
  rw [pow_succ (2:ℝ) l]
  rw [he] at hu
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
