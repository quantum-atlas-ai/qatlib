/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DecisionTree
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.SharpSearch
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClassicalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Classical lower bound and matching with-replacement upper bound

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

variable [Fintype I]

/-- On some small nonempty set the failure is at least a fixed constant
times the initial error to the (q+1)-st power. The tested positions may
adapt to earlier answers, and the distribution of the random seed is arbitrary. -/
theorem classical_lower [Fintype J] (p : J → ℝ) (w : J → Tree I)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hw : ∀ j, tests (w j) ≤ q) :
    ∃ T : Finset I, 0 < fraction T ∧ fraction T ≤ ((q+1:ℕ):ℝ)/Fintype.card I ∧
      fraction T^(q+1) ≤ (3*((q+1:ℕ):ℝ))^(q+1) * risk p w T := by
  have hz : (risk p w ∅ : ℂ) = 0 := by simp [risk]
  have ho : (risk p w Finset.univ : ℂ) = 1 := by simp [risk,hs]
  obtain ⟨T,h₁,h₂,h₃⟩ := hard (randomized p w hw) hz ho
  have hr : 0 ≤ risk p w T :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (by split <;> norm_num)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at h₃
  exact ⟨T,h₁,h₂,h₃⟩

/-- The sampled list is the entire random seed. Upon failure continue
with its tail, and upon success stop on the current item. -/
def withReplacement : (q : ℕ) → (Fin (q+1) → I) → Tree I
  | 0, s => .emit (s 0)
  | q+1, s => .test (s 0) (withReplacement q (Fin.tail s)) (.emit (s 0))

omit [Fintype I] [DecidableEq I] in
/-- A length-(q+1) sample requires at most q tests, including the possibility
of returning an untested item. -/
theorem with_replacement_tests (q : ℕ) (s : Fin (q+1) → I) :
    tests (withReplacement q s) = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [withReplacement,tests,ih]

omit [Fintype I] in
/-- Agreement with the explicit recursive routine for Equation (10). -/
theorem implements (T : Finset I) (q : ℕ) (s : Fin (q+1) → I) :
    returned T (withReplacement q s) = (Cost.run (marking T) q s).1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [withReplacement,returned,Cost.run]
    by_cases hs : s 0 ∈ T <;> simp [hs,marking,returned,ih]

/-- Independent uniform sampling saturates the classical error exponent in
the same model used for the lower bound. -/
theorem classical_upper [Nonempty I] (q : ℕ) :
    ∃ p : (Fin (q+1) → I) → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      ∀ T : Finset I, risk p (withReplacement q) T = fraction T^(q+1) := by
  let p (s : Fin (q+1) → I) := ∏ j, BornProb (Uniform I) (s j)
  have hn : Normalized (Uniform I) := normalized_uniform Fintype.card_pos
  refine ⟨p,fun s => Finset.prod_nonneg fun _ _ => sq_nonneg _,?_,fun T => ?_⟩
  · simpa only [Cost.average,mul_one] using Cost.constant hn (q+1) 1
  · rw [← initial_error,← Cost.classical_error _ hn,risk,Cost.average]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [implements,Cost.lost]
    have he (i : I) : marking T i = false ↔ i ∈ T := by simp [marking]
    simp only [he]
    rfl

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
