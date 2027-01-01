/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Optimum
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The printed lower bounds for finite and unbounded algorithms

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

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}


open scoped ENNReal

/-- A common upper bound on all conditional expectations, with no
prior restriction and no bound on the number of control steps. -/
inductive Peak (n : ℕ) (T : ℝ) : Prop where
  | finite {D : ℕ} {O : Fin n → Operator D} (h : Access O) (a : Exact O)
      (hc : ∀ x, time a x ≤ T) : Peak n T
  | looping {D : ℕ} {O : Fin n → Operator D} (h : Access O) (a : Search O)
      (hc : ∀ x, expense a x ≤ ENNReal.ofReal T) (ht : 0 ≤ T) : Peak n T

theorem root_peak (hn : 0 < n) {T : ℝ} (h : Peak n T) :
    Real.sqrt (n-1:ℕ) / 2 ≤ T := by
  have hh : (n:ℝ)*Real.sqrt (n-1:ℕ)/2 ≤ (n:ℝ)*T := by
    cases h with
    | finite ha a hc =>
      obtain ⟨ho,hf⟩ := access_rule ha
      have he := (finite_subset univ ho hf a).trans
        (sum_le_sum (s := univ) (fun x _ => hc x))
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he
    | looping ha a hc ht =>
      obtain ⟨ho,hf⟩ := access_rule ha
      have he := subset univ ho hf a (T := fun _ => T) (fun _ => ht) (fun x _ => hc x)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he
  rw [mul_div_assoc] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr hn)

/-- Proposition 2.3 including both links of the chain, also for a list
of size one. The rounded constants follow without rounding up a maximum. -/
theorem proposition_2_3 (hn : 0 < n) {T : ℝ} (h : Peak n T) :
    0.206 / Real.arcsin (1 / Real.sqrt (n:ℝ)) - 0.316 ≤ T ∧
    0.206 * Real.sqrt (n:ℝ) - 1 ≤
      0.206 / Real.arcsin (1 / Real.sqrt (n:ℝ)) - 0.316 := by
  obtain ⟨ha,hb⟩ := constants n hn
  refine ⟨by linarith only [ha,hb,root_peak hn h],?_⟩
  by_cases hh : 2 ≤ n
  · exact prop_2_3 n hh _ le_rfl
  have hn' : n = 1 := by omega
  subst n
  have hp : (0:ℝ) ≤ 0.206 / Real.arcsin 1 :=
    div_nonneg (by norm_num) (Real.arcsin_pos.mpr one_pos).le
  rw [Nat.cast_one,Real.sqrt_one,div_one]
  linarith

/-- Proposition 2.4 at the actual infimum, with zero-weight inputs allowed. -/
theorem proposition_2_4 (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbDist n p)
    (ho : Antitone p) : 0.206 * adviceSqrtSum p - 1 ≤ optimum p := by
  have h0 : 0 ≤ adviceSqrtSum p := sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (Real.sqrt_nonneg _)
  linarith only [h0,(bounds hn hp ho).1]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
