/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Nodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evaluating the moment test at arbitrary sample locations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- A linear combination of successive moments corresponding
to multiplication by the polynomial vanishing at far sites. -/
def probe (δ : ℝ) : Nodes → (ℕ → ℝ) → ℕ → ℝ
  | [], m, k => m k
  | a::as, m, k => probe δ as m k - weightAt δ a.1 * probe δ as m (k+1)

/-- Weighted sampling respects real linear combinations. -/
theorem sample_diff (l : Nodes) (f g : ℝ → ℝ) (a : ℝ) :
    sample l f - a * sample l g = sample l (fun x => f x - a*g x) := by
  induction l with
  | nil => simp [sample]
  | cons z zs ih =>
    simp only [sample,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add,show ∀ x y u v : ℝ, x+y-(u+v) = (x-u)+(y-v) by intros;ring,
      ih,mul_sub,mul_left_comm a]

/-- The moment combination is exactly the signed sample of
the test polynomial, including repeated or coincident sites. -/
theorem probe_eval (δ : ℝ) (l t : Nodes) (k : ℕ) :
    probe δ l (moment t) k = sample t (fun x => x^k * factors δ l x) := by
  induction l generalizing k with
  | nil => simp [probe,sample,moment,factors]
  | cons z zs ih =>
    rw [probe,ih,ih,sample_diff]
    apply congrArg (sample t)
    funext x
    rw [factors,pow_succ]
    ring

/-- The sum over a given list is bounded by its length times
a bound on the individual weighted values. -/
theorem sample_bound (l : Nodes) (f : ℝ → ℝ) (M : ℝ)
    (h : ∀ a ∈ l, |a.2 * f a.1| ≤ M) :
    |sample l f| ≤ l.length*M := by
  induction l with
  | nil => simp [sample]
  | cons z zs ih =>
    have he := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    change |z.2*f z.1 + sample zs f| ≤ _
    exact (abs_add_le _ _).trans (add_le_add (h _ List.mem_cons_self) he)

/-- On its own list the test at degree one has magnitude
at most nδ2ⁿ. This estimate does not involve the largest site. -/
theorem probe_bound {δ : ℝ} (hd : 0 < δ) {l : Nodes} (hl : Light l) :
    |probe δ l (moment l) 1| ≤ l.length * (δ*2^l.length) := by
  rw [probe_eval]
  apply sample_bound
  intro a ha
  rw [pow_one,abs_mul,abs_mul]
  by_cases he : δ ≤ |a.1|
  · rw [kill_far hd ha he,abs_zero,mul_zero,mul_zero]
    positivity
  exact (mul_le_of_le_one_left (by positivity) (hl a ha)).trans
    (mul_le_mul (not_le.mp he).le (near_bound hd l (not_le.mp he).le)
      (abs_nonneg _) hd.le)

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
