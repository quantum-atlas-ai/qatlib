/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Weight

@[expose] public section

/-!
# A finite generating-function estimate

The weights here need not sum to one. Multiplication by a scalar on
non-bypass labels gives the exact generating function of their Hamming
weight before the concentration estimate.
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

variable [Fintype A] [DecidableEq A]

/-- Unnormalized upper tail of the Hamming weight. -/
def tail (z : A) (f : A → ℝ) (n h : ℕ) :=
  ∑ a : Fin n → A, if h < count z a then ∏ i, f (a i) else 0

theorem tilt (z : A) (f : A → ℝ) (u : ℝ) :
    ∑ x, f x * u^bit z x = (∑ x, f x) + (u-1)*((∑ x, f x)-f z) := by
  have he (x : A) : f x * u^bit z x =
      u*f x - (if x = z then (u-1)*f z else 0) := by
    by_cases h : x = z <;> simp [bit,h] <;> ring
  rw [Finset.sum_congr rfl fun x _ => he x,Finset.sum_sub_distrib,← Finset.mul_sum,
    Fintype.sum_ite_eq']
  ring

theorem generating (z : A) (f : A → ℝ) (u : ℝ) (n : ℕ) :
    ∑ a : Fin n → A, (∏ i, f (a i)) * u^count z a =
      ((∑ x, f x) + (u-1)*((∑ x, f x)-f z))^n := by
  rw [← tilt]
  have he := Fintype.prod_sum (fun _ : Fin n => fun x : A => f x * u^bit z x)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at he
  exact he.symm

theorem tail_nonneg (z : A) {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (n h : ℕ) :
    0 ≤ tail z f n h := by
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · exact Finset.prod_nonneg fun _ _ => hf _
  · exact le_rfl

theorem tail_moment (z : A) {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) {u : ℝ}
    (hu : 1 ≤ u) (n h : ℕ) :
    tail z f n h * u^h ≤ ((∑ x, f x) + (u-1)*((∑ x, f x)-f z))^n := by
  rw [← generating,tail,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hx := Finset.prod_nonneg (s := Finset.univ)
    (f := fun i => f (a i)) (fun i _ => hf _)
  split
  next hh => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hh.le) hx
  next =>
    rw [zero_mul]
    exact mul_nonneg hx (pow_nonneg (zero_le_one.trans hu) _)

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
