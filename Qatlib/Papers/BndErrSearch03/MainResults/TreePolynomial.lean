/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.WordTranslation
public import Qatlib.Papers.BndErrSearch03.MainResults.Alternating

@[expose] public section

/-!
# Approximate degree of an alternating tree

The corollary in [HoyerMoscaDeWolf2003, p. 8] follows by applying
the acceptance-polynomial theorem to the constructed standard
query circuit. The polynomial approximates all assignments uniformly,
and the minimal degree is bounded by its actual total degree.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath Matrix

variable {L R : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]

/-- A real polynomial approximates the truth value uniformly within 1/10
on the Boolean cube. -/
def approximates (p : MvPolynomial L ℝ) (f : (L → Bool) → Bool) : Prop :=
  ∀ x, |MvPolynomial.eval (boolValue x) p - (if f x then 1 else 0)| ≤ 1 / 10

/-- Approximate degree at error 1/10. Existence of an approximant will
be established along with the bound, so the defining set is nonempty. -/
def approximateDegree (f : (L → Bool) → Bool) : ℕ :=
  sInf {n | ∃ p : MvPolynomial L ℝ, approximates p f ∧ p.totalDegree = n}

/-- The true-answer probability of the measured output bit approximates
the Boolean target because both types of decision error are controlled. -/
theorem TreeAlgorithm.acceptance {A : TreeAlgorithm L} {f : (L → Bool) → Bool}
    (h : A.computes f) (x : L → Bool) :
    |mass (fun z => A.run x z ((A.seed,false),A.address,false)) (fun z => z.1.2) -
      (if f x then 1 else 0)| ≤ 1 / 10 := by
  let v := fun z => A.run x z ((A.seed,false),A.address,false)
  let b := fun z : (A.Record × Bool) × L × Bool => z.1.2
  have hv : Normalized v := column_normalized (A.word.unitary x) _
  have hc : mass v (fun z => decide (b z ≠ f x)) ≤ 1 / 10 := h x
  change |mass v b - (if f x then 1 else 0)| ≤ 1 / 10
  cases hf : f x with
  | false =>
    have he : (fun z => decide (b z ≠ f x)) = b := by
      funext z
      rw [hf]
      cases b z <;> rfl
    rw [he] at hc
    simpa only [Bool.false_eq_true, ↓reduceIte, sub_zero, abs_of_nonneg (mass_nonneg v b)]
      using hc
  | true =>
    have he : (fun z => decide (b z ≠ f x)) = (fun z => !(b z)) := by
      funext z
      rw [hf]
      cases b z <;> rfl
    rw [he, mass_not hv] at hc
    rw [ite_eq_left rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (mass_le_one hv b))]
    exact hc

/-- The explicit real multilinear approximant for an alternating tree is
the acceptance polynomial of its standard query evaluator. -/
theorem tree_polynomial {d N : ℕ} {a : Bool} {f : (L → Bool) → Bool}
    (h : Alternating L d N a f) :
    ∃ p : MvPolynomial L ℝ, approximates p f ∧
      (∀ m, p.coeff m ≠ 0 → ∀ i, m i ≤ 1) ∧
      (p.totalDegree : ℝ) ≤ 4 * budget ^ d * Real.sqrt N := by
  obtain ⟨A, ha, hc⟩ := and_or_tree h
  obtain ⟨p, hd, hm, he⟩ := A.word.polynomial ((A.seed,false),A.address,false)
    (fun z => z.1.2)
  refine ⟨p, fun x => ?_, hm, ?_⟩
  · rw [he]
    exact TreeAlgorithm.acceptance ha x
  have hd' : (p.totalDegree : ℝ) ≤ 2 * A.calls := by exact_mod_cast hd
  linarith

/-- The least possible total degree is bounded uniformly over trees
of a given size and depth. -/
theorem tree_degree {d N : ℕ} {a : Bool} {f : (L → Bool) → Bool}
    (h : Alternating L d N a f) :
    (approximateDegree f : ℝ) ≤ 4 * budget ^ d * Real.sqrt N := by
  obtain ⟨p, hp, _, hd⟩ := tree_polynomial h
  have he : approximateDegree f ≤ p.totalDegree :=
    Nat.sInf_le (show p.totalDegree ∈
      {n | ∃ q : MvPolynomial L ℝ, approximates q f ∧ q.totalDegree = n} from ⟨p, hp, rfl⟩)
  exact (show (approximateDegree f : ℝ) ≤ p.totalDegree by exact_mod_cast he).trans hd

/-- The approximate degree of any fixed-depth N-variable family
of alternating AND-OR trees is O(√N). -/
theorem fixed_depth_degree {d : ℕ} (N : ℕ → ℕ) (a : ℕ → Bool)
    (f : ∀ k, (Fin (N k) → Bool) → Bool)
    (h : ∀ k, Alternating (Fin (N k)) d (N k) (a k) (f k)) :
    Asymptotics.IsBigO Filter.atTop (fun k => (approximateDegree (f k) : ℝ))
      (fun k => Real.sqrt (N k)) := by
  refine Asymptotics.IsBigO.of_bound (4 * budget ^ d) (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact tree_degree (h k)

end Qatlib.Papers.BndErrSearch03.MainResults.Search
