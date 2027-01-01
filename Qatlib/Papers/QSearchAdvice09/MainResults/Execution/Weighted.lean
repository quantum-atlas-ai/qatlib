/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Lower bounds on the positive support of a sorted advice law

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

/-- The positive-weight part of any prefix is again a prefix. -/
theorem location {p : Fin n → ℝ} (ho : Antitone p) (k : ℕ)
    {x : Fin n} (hx : x ∈ (front n k).filter (fun i => 0 < p i)) :
    x.val+1 ≤ ((front n k).filter (fun i => 0 < p i)).card := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have hh := (mem_front _).mp ha
  rw [← front_card (show x.val+1 ≤ n by omega)]
  refine card_le_card (fun y hy => ?_)
  have h := (mem_front _).mp hy
  exact mem_filter.mpr ⟨(mem_front _).mpr (by omega),
    hb.trans_le (ho (Fin.le_iff_val_le_val.mpr (by omega)))⟩

/-- Lower cost assigned to a rank only if it has positive probability. -/
def floorCost (p : Fin n → ℝ) (x : Fin n) :=
  if 0<p x then Real.sqrt x.val / 2 else 0

/-- Use majorization on the positive support for any source of
input-dependent lower bounds. -/
theorem from_subsets {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p)
    {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (hb : ∀ S : Finset (Fin n), (∀ x ∈ S, 0<p x) →
      (S.card:ℝ)*Real.sqrt (S.card-1:ℕ)/2 ≤ ∑ x ∈ S,T x) :
    average p (floorCost p) ≤ average p T := by
  apply by_prefix hp hp'
  intro k _
  let S := (front n k).filter (fun i => 0<p i)
  have he : ∑ i ∈ front n k, floorCost p i = ∑ i ∈ S, Real.sqrt (i.val:ℝ)/2 := by
    simp only [S,sum_filter,floorCost]
  rw [he]
  calc
    _ ≤ ∑ _ ∈ S, Real.sqrt (S.card-1:ℕ)/2 := by
      apply sum_le_sum
      intro i hi
      have hr : i.val+1 ≤ S.card := location hp' k hi
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast (show i.val ≤ S.card-1 by omega))) (by norm_num)
    _ = (S.card:ℝ)*Real.sqrt (S.card-1:ℕ)/2 := by
      rw [sum_const,nsmul_eq_mul,mul_div_assoc]
    _ ≤ ∑ x ∈ S, T x :=
      hb S (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hT i)

/-- Transfer the bound on all subsets to sorted advice. Costs are
bounded only on the support. No ordering is imposed on T. -/
theorem weighted {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p)
    (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (hf : OneCall O) (a : Search O) {T : Fin n → ℝ} (hT : ∀ x, 0 ≤ T x)
    (hc : ∀ x, 0<p x → expense a x ≤ ENNReal.ofReal (T x)) :
    average p (floorCost p) ≤ average p T := by
  exact from_subsets hp hp' hT fun S hS => subset S ho hf a hT (fun x hx => hc x (hS x hx))

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
