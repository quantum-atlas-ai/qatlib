/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.ValidationCorrection
public import Qatlib.Concepts.Coding.Decoding.CodingDecoding.CssTesters.CssCode

@[expose] public section

/-!
# Logical correctness from the support of the residual chain

Theorem 1 of [UnionFind17] concerns equality up to a stabilizer.
The observed boundary alone gives equality of syndromes. A residual
chain supported on fewer than the CSS distance many qubits is a
stabilizer. This proves the pure-erasure case for the actual
validation algorithm and gives a support criterion for mixed cases.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped ENat Matrix

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E K : Type*} [Fintype E] [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- A zero-syndrome Z chain lighter than the CSS distance is a Z stabilizer. -/
theorem short_zero_syndrome_stabilizer (c : CssData E V K) (r : E → ZMod 2)
    (hzero : c.hX *ᵥ r = 0) (hshort : (bitWeight r : ℕ∞) < cssDistance c) :
    r ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  by_contra hnontrivial
  apply (not_le_of_gt hshort)
  unfold cssDistance
  exact (min_le_left _ _).trans (sInf_le ⟨r, hzero, hnontrivial, rfl⟩)

/-- The residual of equal-syndrome chains is a stabilizer if its enclosing
support has size less than the distance of the underlying CSS code. -/
theorem same_boundary_short_residual (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX)
    (x z : E → ZMod 2) (heq : g.boundary x = g.boundary z)
    (region : Finset E) (hregion : ∀ e ∉ region, x e = z e)
    (hsize : (region.card : ℕ∞) < cssDistance c) :
    x - z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  apply short_zero_syndrome_stabilizer c
  · change Matrix.mulVecLin c.hX (x - z) = 0
    rw [← hcheck, map_sub, heq, sub_self]
  · apply lt_of_le_of_lt _ hsize
    exact_mod_cast (show bitWeight (x - z) ≤ region.card from by
      apply Finset.card_le_card
      intro e he
      by_contra hnot
      exact (Finset.mem_filter.mp he).2 (by simp [hregion e hnot]))

/-- In the pure-erasure case, the actual syndrome validation stops with
exactly the initially erased physical edges. -/
theorem validate_pure_erasure (g : ErasedEdges V E) (x : E → ZMod 2)
    (erasure : Finset E) (herror : ∀ e ∉ erasure, x e = 0) :
    fullyGrown (g.validateErasure (g.boundary x) erasure) = erasure := by
  have hn : uncoveredErrors x erasure = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    have hh : x e ≠ 0 ∧ e ∉ erasure := by simpa [uncoveredErrors] using he
    exact hh.1 (herror e hh.2)
  rw [g.validate_erasure_eq_at_error_budget, hn]
  simp only [Finset.card_empty, Nat.mul_zero, growRounds]
  ext e
  simp [fullyGrown, liftErasure]

/-- Algorithm 1 followed by a syndrome-realizing erasure correction recovers
every pure erasure of size less than the CSS distance, up to a Z stabilizer.
Any supported correction with the specified syndrome has this property. -/
theorem pure_erasure_logical_correction (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX)
    (x : E → ZMod 2) (erasure : Finset E) (herror : ∀ e ∉ erasure, x e = 0)
    (hsize : (erasure.card : ℕ∞) < cssDistance c) :
    let active := fullyGrown (g.validateErasure (g.boundary x) erasure)
    (∃ z : E → ZMod 2, (∀ e ∉ active, z e = 0) ∧ g.boundary z = g.boundary x) ∧
      ∀ z : E → ZMod 2, (∀ e ∉ active, z e = 0) → g.boundary z = g.boundary x →
        x - z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  dsimp only
  refine ⟨g.observed_validation_supports_correction x erasure, ?_⟩
  rw [g.validate_pure_erasure x erasure herror]
  intro z hz hzsyn
  refine g.same_boundary_short_residual c hcheck x z hzsyn.symm erasure ?_ hsize
  intro e he
  rw [herror e he, hz e he]

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
