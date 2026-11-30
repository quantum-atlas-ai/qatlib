/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

/-!
# Vertex support of noisy syndrome readings

[GuEtAl2024OneShotLDPC], Definition 4.3 of the
[fixed preprint](https://arxiv.org/pdf/2306.12470v2), distinguishes the
number of noisy checks from the number of vertices with any noisy check.
Use the measured check labels grouped by vertex, with a uniform bound on
the number of labels in each group.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.OneShotLDPC23

variable {V : Type*} {Check : V → Type*} [Fintype V] [∀ v, Fintype (Check v)]

/-- The number of noisy readings among the checks associated with a vertex. -/
def localNoiseWeight (noise : (v : V) → Check v → Bool) (v : V) : ℕ :=
  (Finset.univ.filter fun c => noise v c = true).card

/-- The vertices where at least one reading is noisy. -/
def vertexNoiseSupport (noise : (v : V) → Check v → Bool) : Finset V :=
  Finset.univ.filter fun v => localNoiseWeight noise v ≠ 0

/-- The Hamming weight of the noisy readings over the vertex-indexed check labels. -/
def checkNoiseWeight (noise : (v : V) → Check v → Bool) : ℕ :=
  ∑ v, localNoiseWeight noise v

/-- Each occupied vertex contributes between one and `r` noisy checks. -/
theorem vertex_support_bounds (noise : (v : V) → Check v → Bool) {r : ℕ}
    (hchecks : ∀ v, Fintype.card (Check v) ≤ r) :
    (vertexNoiseSupport noise).card ≤ checkNoiseWeight noise ∧
      checkNoiseWeight noise ≤ r * (vertexNoiseSupport noise).card := by
  have hsum :
      checkNoiseWeight noise = ∑ v ∈ vertexNoiseSupport noise, localNoiseWeight noise v := by
    unfold checkNoiseWeight vertexNoiseSupport
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by by_cases h : localNoiseWeight noise v = 0 <;> simp [h]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    calc
      _ = ∑ _ ∈ vertexNoiseSupport noise, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2
  · rw [hsum]
    calc
      _ ≤ ∑ _ ∈ vertexNoiseSupport noise, r := by
        apply Finset.sum_le_sum
        intro v _
        exact Finset.card_filter_le _ _ |>.trans (hchecks v)
      _ = _ := by simp [Nat.mul_comm]

end Qatlib.Papers.OneShotLDPC23
