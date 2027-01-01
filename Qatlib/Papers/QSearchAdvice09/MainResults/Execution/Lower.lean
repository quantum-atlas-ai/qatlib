/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Machine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Uniform input subsets and the unbounded expected-query lower bound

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

/-- The exact progress inequality for an unbounded adaptive machine.
Only the expected query cost on the given subset is charged. -/
theorem zero_error (S : Finset (Fin n)) (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (hf : OneCall O) (a : Search O) {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (hc : ∀ x ∈ S, expense a x ≤ ENNReal.ofReal (T x)) :
    (S.card:ℝ)^2 ≤ S.card + 2*Real.sqrt (S.card-1:ℕ)*(∑ x ∈ S, T x) := by
  let f := fun t : ℝ => S.card*((1+t)+(1+t)*S.card*t) +
    2*Real.sqrt (S.card-1:ℕ)*(∑ x ∈ S, T x)
  have he (t : ℝ) (ht : 0<t) : (S.card:ℝ)^2 ≤ f t := by
    obtain ⟨P,r,hp,hs,hq⟩ := approximate S a ht hT hc
    exact finite S ho hf hp a.density r ht T (fun x _ => hs x) hq
  have hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
    have h : Continuous f := by unfold f;fun_prop
    exact h.continuousWithinAt
  have hh := ge_of_tendsto hl
    (eventually_mem_nhdsWithin.mono fun x (hx : x ∈ Set.Ioi (0:ℝ)) => he x hx)
  simpa [f] using hh

/-- Solve the finite-subset progress inequality, retaining small
cardinalities at which the query bound is zero. -/
theorem from_loss (S : Finset (Fin n)) {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (h : (S.card:ℝ)^2 ≤ S.card+2*Real.sqrt (S.card-1:ℕ)*(∑ x ∈ S,T x)) :
    (S.card:ℝ)*Real.sqrt (S.card-1:ℕ)/2 ≤ ∑ x ∈ S, T x := by
  by_cases hm : 1 < S.card
  · have hp : 0 < Real.sqrt (S.card-1:ℕ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.sub_pos_of_lt hm)
    apply le_of_mul_le_mul_left _ hp
    have hs : (Real.sqrt (S.card-1:ℕ))^2 = (S.card:ℝ)-1 := by
      rw [Real.sq_sqrt (by positivity),Nat.cast_sub hm.le,Nat.cast_one]
    linarith only [h,congrArg (fun r => (S.card:ℝ)*r) hs]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hm)]
    simpa using (sum_nonneg fun x (_ : x ∈ S) => hT x)

/-- The mean over any m candidate labels is at least √(m−1)/2.
The form with a sum includes singleton and empty subsets. -/
theorem subset (S : Finset (Fin n)) (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (hf : OneCall O) (a : Search O) {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (hc : ∀ x ∈ S, expense a x ≤ ENNReal.ofReal (T x)) :
    (S.card:ℝ)*Real.sqrt (S.card-1:ℕ)/2 ≤ ∑ x ∈ S, T x := by
  exact from_loss S hT (zero_error S ho hf a hT hc)

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
