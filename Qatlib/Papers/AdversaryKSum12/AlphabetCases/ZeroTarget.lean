/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryKSum12.ArrayWitness.SourceModel
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Constant zero-target instances over a finite group

The small-alphabet discussion in [BelovsSpalek2012], §1
observes that a sufficiently long input always has a zero sum when the tuple size equals
the group order. A monochromatic tuple suffices whenever its size annihilates every element.

[Fixed preprint](https://arxiv.org/abs/1206.6528v2).
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.AdversaryKSum12.AlphabetCases

open Qatlib.Papers.AdversaryKSum12.ArrayWitness

/-- Over a finite abelian group annihilated by positive `k`, more than
`|G| * (k-1)` coordinates force a monochromatic zero-sum `k`-subset. -/
theorem kSum_zero_of_annihilator {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n k : ℕ} (hk : 0 < k) (hkill : ∀ g : G, k • g = 0)
    (hn : Fintype.card G * (k - 1) < n) (x : Fin n → G) : KSumProblem 0 k x := by
  classical
  obtain ⟨g, hg⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card x
    (show Fintype.card G * (k - 1) < Fintype.card (Fin n) by simpa using hn)
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ.filter fun i => x i = g).card by omega)
  refine ⟨s, hcard, ?_⟩
  calc
    ∑ i ∈ s, x i = ∑ _i ∈ s, g := Finset.sum_congr rfl
      (fun i hi => (Finset.mem_filter.mp (hsub hi)).2)
    _ = 0 := by rw [Finset.sum_const, hcard, hkill]

/-- If the tuple size is the group order, the source zero-target predicate is true on
every word past the explicit pigeonhole threshold in the small-alphabet regime. -/
theorem kSum_group_order_zero {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hn : Fintype.card G * (Fintype.card G - 1) < n) (x : Fin n → G) :
    KSumProblem 0 (Fintype.card G) x :=
  kSum_zero_of_annihilator Fintype.card_pos (fun _ => card_nsmul_eq_zero) hn x

end Qatlib.Papers.AdversaryKSum12.AlphabetCases
