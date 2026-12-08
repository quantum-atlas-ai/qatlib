/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Row.Markov
public import Qatlib.Papers.Influence26.InfluenceBound.Dual.Functional
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Endpoint derivatives and separation from the positive orthant

[Turturean2026], Lemmas 6.1 and 6.6. These statements retain the endpoint at one
and allow the compact convex set to be any subset of a finite real coordinate space.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

open Polynomial

/-- A polynomial bounded by one on the signed interval has derivative of magnitude at most
its degree bound squared at the right endpoint. -/
theorem abs_derivative_at_one_le_degree_sq (D : ℕ) (p : Polynomial ℝ)
    (hd : p.natDegree ≤ D) (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    |p.derivative.eval 1| ≤ (D : ℝ) ^ 2 := by
  have upper (q : Polynomial ℝ) (hq : q.natDegree ≤ D)
      (hbq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |q.eval x| ≤ 1) : q.derivative.eval 1 ≤ (D : ℝ) ^ 2 := by
    have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1)
      le_rfl (degree_le_of_natDegree_le hq) hbq
    simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one] at h
    simpa using h
  have hneg := upper (-p) (by simpa using hd) (fun x hx => by simpa using hb x hx)
  rw [derivative_neg, eval_neg] at hneg
  exact abs_le.mpr ⟨by linarith, upper p hd hb⟩

/-- A compact convex set disjoint from the nonnegative orthant admits a nonnegative
coefficient vector whose scalar product with each point of the set is strictly negative. -/
theorem exists_nonnegative_separator {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hc : IsCompact C) (hv : Convex ℝ C) (hd : ∀ x ∈ C, ¬ ∀ i, 0 ≤ x i) :
    ∃ κ : ι → ℝ, (∀ i, 0 ≤ κ i) ∧ ∀ x ∈ C, ∑ i, κ i * x i < 0 := by
  classical
  let P : Set (ι → ℝ) := {v | ∀ i, 0 ≤ v i}
  have hP : Convex ℝ P := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hclosed : IsClosed P := by
    have eq : P = ⋂ i : ι, {v : ι → ℝ | 0 ≤ v i} := by ext v; simp [P]
    rw [eq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  obtain ⟨φ, u, r, hC, hur, hpos⟩ := geometric_hahn_banach_compact_closed hv hc hP hclosed
    (Set.disjoint_left.mpr fun x hx hp => hd x hx hp)
  have hr : r < 0 := by simpa only [map_zero] using hpos 0 (fun _ => le_rfl)
  refine ⟨fun i => φ (Pi.single i 1), Dual.coeff_nonneg φ r hpos, fun x hx => ?_⟩
  rw [← Dual.functional_eq_sum φ x]
  exact (hC x hx).trans (hur.trans hr)

end Qatlib.Papers.Influence26.InfluenceBound
