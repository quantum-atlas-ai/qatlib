/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Module

@[expose] public section

/-!
# From prefix bounds to average-case search costs

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
variable {n : ℕ}

/-- The first k advice positions, using zero-based register indices. -/
def front (n k : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val < k)

/-- A position belongs to a prefix exactly up to the specified boundary. -/
theorem mem_front {k : ℕ} (x : Fin n) : x ∈ front n k ↔ x.val < k := by
  simp [front]

/-- Cardinality of every available prefix, including zero and n. -/
theorem front_card {k : ℕ} (h : k ≤ n) : (front n k).card = k := by
  have he : (front n k).image Fin.val = Finset.range k := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr ((mem_front _).mp hx)
    · intro hi
      have hk := mem_range.mp hi
      exact mem_image.mpr ⟨⟨i,hk.trans_le h⟩,(mem_front _).mpr hk,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,card_range]

/-- Expectations of query costs with respect to an advice law. -/
def average (p f : Fin n → ℝ) := ∑ i, p i * f i

/-- Extend costs and probabilities by zero at nonexistent labels. -/
def beyond (f : Fin n → ℝ) (i : ℕ) := if hi : i < n then f ⟨i,hi⟩ else 0

/-- The finite-register sum over a prefix is the corresponding partial sum. -/
theorem front_sum (f : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    ∑ x ∈ front n k, f x = ∑ i ∈ Finset.range k, beyond f i := by
  apply sum_bij (fun x _ => x.val)
  · exact fun x hx => mem_range.mpr ((mem_front _).mp hx)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    have hx := mem_range.mp hi
    exact ⟨⟨i,hx.trans_le hk⟩,(mem_front _).mpr hx,rfl⟩
  · intro i _
    simp [beyond]

private theorem full (p f : Fin n → ℝ) :
    average p f = ∑ i ∈ Finset.range n, beyond p i • beyond f i := by
  simpa [average,beyond] using!
    (Fin.sum_univ_eq_sum_range (fun i => beyond p i • beyond f i) n)

/-- Prefix dominance implies domination of the actual weighted cost.
No ordering is assumed on either algorithm's input-dependent costs. -/
theorem by_prefix {p a b : Fin n → ℝ} (hp : IsProbDist n p) (ho : Antitone p)
    (h : ∀ k, k ≤ n → ∑ x ∈ front n k, a x ≤ ∑ x ∈ front n k, b x) :
    average p a ≤ average p b := by
  have hc (k) (hk : k ≤ n) :
      ∑ i ∈ Finset.range k, beyond a i ≤ ∑ i ∈ Finset.range k, beyond b i := by
    simpa only [front_sum _ hk] using h k hk
  rw [full,full,sum_range_by_parts (beyond p) (beyond a),
    sum_range_by_parts (beyond p) (beyond b)]
  simp only [smul_eq_mul]
  apply sub_le_sub
  · apply mul_le_mul_of_nonneg_left (hc n le_rfl)
    unfold beyond
    split
    · apply hp.1
    · exact le_rfl
  · apply sum_le_sum
    intro i hi
    have hn := mem_range.mp hi
    apply mul_le_mul_of_nonpos_left (hc _ (by omega))
    apply sub_nonpos.mpr
    rw [beyond,beyond,dite_eq_left (show i+1<n by omega),dite_eq_left (show i<n by omega)]
    exact ho (Fin.le_iff_val_le_val.mpr (Nat.le_succ _))

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
