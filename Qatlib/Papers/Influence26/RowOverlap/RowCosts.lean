/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.TwoSided.CauchySchwarz

/-!
# Positivity of the costs in the two-sided weighted inequality

[Turturean2026], Lemma 5.3. A positive overlap forces a positive coordinate on
each side. Nonempty index families ensure that every row occurs in a pair.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

/-- Positive overlap of nonnegative vectors forces both full coordinate sums to be positive. -/
theorem positive_costs_of_overlap {ι : Type*} [Fintype ι] (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h : 0 < ∑ i ∈ s, a i * b i) :
    0 < ∑ i, a i ∧ 0 < ∑ i, b i := by
  obtain ⟨j, _, hj⟩ : ∃ j ∈ s, 0 < a j * b j := by
    by_contra! hz
    exact (not_lt_of_ge (Finset.sum_nonpos hz)) h
  have ap : 0 < a j := lt_of_le_of_ne (ha j) (fun e => by rw [← e, zero_mul] at hj; exact lt_irrefl _ hj)
  have bp : 0 < b j := lt_of_le_of_ne (hb j) (fun e => by rw [← e, mul_zero] at hj; exact lt_irrefl _ hj)
  exact ⟨ap.trans_le (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)),
    bp.trans_le (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ j))⟩

/-- All row reciprocals in the unweighted conclusion have positive denominators, and
their product sum satisfies the same constant as the weighted pair test. -/
theorem remove_weights_with_positive_costs {α β ι : Type*} [Fintype ι]
    (O : Finset α) (N : Finset β) (hO : O.Nonempty) (hN : N.Nonempty)
    (a : α → ι → ℝ) (b : β → ι → ℝ) (ha : ∀ x j, 0 ≤ a x j) (hb : ∀ y j, 0 ≤ b y j)
    (D : α → β → Finset ι) (C : ℝ) (hC : 0 ≤ C)
    (hpos : ∀ x ∈ O, ∀ y ∈ N, ∀ w : ι → ℝ, (∀ i, 0 < w i) →
      0 < ∑ i ∈ D x y, w i * a x i * b y i)
    (hpairs : ∀ w : ι → ℝ, (∀ i, 0 < w i) →
      ∑ x ∈ O, ∑ y ∈ N, (∑ j ∈ D x y, w j * a x j * b y j)⁻¹ ≤ C * ∑ j, (w j)⁻¹) :
    (∀ x ∈ O, 0 < ∑ i, a x i) ∧ (∀ y ∈ N, 0 < ∑ i, b y i) ∧
      (∑ x ∈ O, (∑ i, a x i)⁻¹) * (∑ y ∈ N, (∑ i, b y i)⁻¹) ≤ C := by
  have both (x) (hx : x ∈ O) (y) (hy : y ∈ N) :=
    positive_costs_of_overlap (D x y) (a x) (b y) (ha x) (hb y)
      (by simpa only [one_mul] using hpos x hx y hy (fun _ => 1) (fun _ => zero_lt_one))
  obtain ⟨x,hx⟩ := hO
  obtain ⟨y,hy⟩ := hN
  exact ⟨fun u hu => (both u hu y hy).1, fun v hv => (both x hx v hv).2,
    abstract_cs O N a b ha hb D C hC hpos hpairs⟩

end Qatlib.Papers.Influence26.InfluenceBound
