/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound in terms of the advised rank

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ENNReal Topology
open Filter


variable {O : Fin n → Operator d}

private theorem slope (k : ℕ) :
    Real.sqrt ((k:ℝ)+1)-1 ≤ Real.sqrt (k:ℝ) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
  have h' := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  nlinarith only [h,h',Real.sqrt_nonneg (k:ℝ),Real.sqrt_nonneg ((k:ℝ)+1)]

/-- The expected rank square root loses at most one in changing from
one-based advice positions to the zero-based bound. -/
theorem rank_shift {p : Fin n → ℝ} (hp : IsProbDist n p) :
    (adviceSqrtSum p - 1)/2 ≤ average p (floorCost p) := by
  have step (i : Fin n) : (p i * Real.sqrt ((i.val:ℝ)+1) - p i)/2 ≤ p i * floorCost p i := by
    by_cases h : 0 < p i
    · rw [floorCost,ite_eq_left h]
      linarith only [mul_le_mul_of_nonneg_left (slope i.val) h.le]
    · simp [le_antisymm (le_of_not_gt h) (hp.1 i)]
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  simpa only [← Finset.sum_div,sum_sub_distrib,hp.2,adviceSqrtSum,average] using h

/-- Proposition 2.4 for the actual variable-time execution. The result
also gives coefficient one half with offset one half. -/
theorem advice {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p)
    (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (hf : OneCall O) (a : Search O) {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (hc : ∀ x, 0<p x → expense a x ≤ ENNReal.ofReal (T x)) :
    (adviceSqrtSum p - 1)/2 ≤ average p T ∧
    0.206*adviceSqrtSum p - 1 ≤ average p T := by
  have h := (rank_shift hp).trans (weighted hp hp' ho hf a hT hc)
  have h₀ : 0 ≤ adviceSqrtSum p := sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (Real.sqrt_nonneg _)
  exact ⟨h, by linarith only [h,h₀]⟩

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
