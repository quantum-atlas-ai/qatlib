/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.ForestPeeling

@[expose] public section

/-!
# The mixed-noise distance benchmark and a decoder certificate

[UnionFind17], Section 3, compares Algorithm 1 with the minimum-weight
decoder for known erasures and additional Pauli errors. Below the
mixed distance bound, a syndrome-compatible candidate is logically
correct whenever its unerased weight is no larger than the actual
error's. This yields an optimal-decoder guarantee and a separate
certificate applicable to the computed peeling output.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped ENat Matrix

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E K : Type*} [Fintype E] [Fintype V] [Fintype K] [DecidableEq E] [DecidableEq V]

/-- Two same-syndrome error chains belong to the same logical class
if the sum of their outside-erasure weights plus the erased size
lies below the CSS distance. -/
theorem mixed_noise_same_logical (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX)
    (x z : E → ZMod 2) (S : Finset E) (hsy : g.boundary x = g.boundary z)
    (hsize : ((S.card + (uncoveredErrors x S).card + (uncoveredErrors z S).card : ℕ) : ℕ∞)
        < cssDistance c) :
    x - z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  let region := (S ∪ uncoveredErrors x S) ∪ uncoveredErrors z S
  have hr : region.card ≤ S.card + (uncoveredErrors x S).card + (uncoveredErrors z S).card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) (uncoveredErrors z S).card)
  apply g.same_boundary_short_residual c hcheck x z hsy region _ (lt_of_le_of_lt ?_ hsize)
  · intro e he
    have hs : e ∉ S := by
      intro hh
      exact he (Finset.mem_union_left _ (Finset.mem_union_left _ hh))
    have hx : x e = 0 := by
      by_contra hx
      exact he (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [uncoveredErrors, hx, hs])))
    have hz : z e = 0 := by
      by_contra hz
      exact he (Finset.mem_union_right _ (by simp [uncoveredErrors, hz, hs]))
    rw [hx, hz]
  · exact_mod_cast hr

/-- Any candidate no heavier off the erasure than the actual error
meets the familiar sufficient condition `t + 2s < d`. -/
theorem mixed_noise_weight_certificate (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX)
    (x z : E → ZMod 2) (S : Finset E) (hsy : g.boundary x = g.boundary z)
    (hweight : (uncoveredErrors z S).card ≤ (uncoveredErrors x S).card)
    (hsize : ((S.card + 2 * (uncoveredErrors x S).card : ℕ) : ℕ∞) < cssDistance c) :
    x - z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  refine g.mixed_noise_same_logical c hcheck x z S hsy (lt_of_le_of_lt ?_ hsize)
  exact_mod_cast (show S.card + (uncoveredErrors x S).card + (uncoveredErrors z S).card ≤
    S.card + 2 * (uncoveredErrors x S).card by omega)

/-- The finite optimal erasure-weight decoder has a feasible minimizer.
It minimizes the number of flipped qubits outside the known erasure. -/
theorem minimum_unerased_correction (g : ErasedEdges V E) (S : Finset E)
    (x : E → ZMod 2) :
    ∃ z : E → ZMod 2, g.boundary z = g.boundary x ∧
      ∀ y : E → ZMod 2, g.boundary y = g.boundary x →
        (uncoveredErrors z S).card ≤ (uncoveredErrors y S).card := by
  classical
  let candidates : Finset (E → ZMod 2) := Finset.univ.filter fun y => g.boundary y = g.boundary x
  have hnonempty : candidates.Nonempty := ⟨x, by simp [candidates]⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image candidates (fun y => (uncoveredErrors y S).card) hnonempty
  refine ⟨z, (Finset.mem_filter.mp hz).2, fun y hy => hmin y ?_⟩
  simp [candidates, hy]

/-- The minimum-weight benchmark achieves logical correction under the
mixed bound. The minimization ranges over a complete finite syndrome fiber. -/
theorem mixed_distance_optimal_decodes (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX) (x : E → ZMod 2) (S : Finset E)
    (hsize : ((S.card + 2 * (uncoveredErrors x S).card : ℕ) : ℕ∞) < cssDistance c) :
    ∃ z : E → ZMod 2, g.boundary z = g.boundary x ∧
      x - z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) ∧
      ∀ y : E → ZMod 2, g.boundary y = g.boundary x →
        (uncoveredErrors z S).card ≤ (uncoveredErrors y S).card := by
  obtain ⟨z, hz, hmin⟩ := g.minimum_unerased_correction S x
  exact ⟨z, hz, g.mixed_noise_weight_certificate c hcheck x z S hz.symm (hmin x rfl) hsize, hmin⟩

/-- When the observed leaf-elimination output satisfies the outside
weight certificate, it also corrects mixed noise under the distance bound. -/
theorem mixed_peel_weight_certificate (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX) (x : E → ZMod 2) (S : Finset E)
    (forest : g.SpanningPeelOrder (fullyGrown (g.validateErasure (g.boundary x) S)))
    (hsize : ((S.card + 2 * (uncoveredErrors x S).card : ℕ) : ℕ∞) < cssDistance c)
    (hweight : (uncoveredErrors (g.peelWord forest.order (g.boundary x)) S).card ≤
      (uncoveredErrors x S).card) :
    x - g.peelWord forest.order (g.boundary x) ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  exact g.mixed_noise_weight_certificate c hcheck x _ S
    (g.validated_forest_peel x S forest).2.symm hweight hsize

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
