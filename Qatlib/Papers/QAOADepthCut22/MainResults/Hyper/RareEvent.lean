/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.TriangleLaw
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Binary
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.OneReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Conditioning on rare large-girth instances

This tests the conditioning step alone at q = 2, depth one and degree
two. The law mixes a single long cycle with disjoint triangles.
It is not the uniform regular model and does not address the
overlap-gap question for even arity at least four.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open Circuit Message.OneLayer
open scoped Classical

/-- Mass assigned to the large-girth outcome. -/
def rare (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

/-- One long cycle with probability 1/(j+1), otherwise j+2 disjoint
triangles. All edges have negative signs in both instances. -/
def mixture (j : ℕ) : Draw 1 1 where
  sites := (j+2)*3
  last := (j+2)*2+j+1
  count := 2
  edges i := if i = 0 then pairs (turn ((j+2)*2+j)) else pairs (triangles (j+2))
  signs _ _ := true
  mass i := if i = 0 then rare j else 1 - rare j
  nonneg i := by
    unfold rare
    split
    · positivity
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by simp))
  total := by simp [Fin.sum_univ_two]
  arity i := by
    split
    · exact (pair_degree turn_ne).1
    · exact (pair_degree triangles_ne).1
  degree i := by
    split
    · exact (pair_degree turn_ne).2
    · exact (pair_degree triangles_ne).2

/-- Neither outcome relies on repeated edges. -/
theorem mixture_simple (j : ℕ) (i : Fin 2) : Function.Injective ((mixture j).edges i) := by
  simp only [mixture]
  split
  · exact turn_distinct (by omega)
  · exact triangles_distinct _

/-- The first outcome satisfies the depth-one girth hypothesis. -/
theorem mixture_girth (j : ℕ) : largeGirth ((mixture j).edges (0 : Fin 2)) 1 := by
  simp only [mixture,ite_true]
  exact turn_girth (n := (j+2)*2+j) (by omega)

/-- The depth-one angle list with its sole angle π/8. -/
def eighth := Message.OneLayer.angle (Real.pi/8)

/-- Normalized one-layer coefficient in hypergraph coordinates. -/
theorem mixture_quarter : (finiteValue 1 eighth eighth 1).re = 1/4 := by
  rw [binary_finite, eighth, quarter]
  norm_num

/-- The layer with both angles π/8 has mean cut fraction three
quarters whenever a sample meets the girth condition. -/
theorem mixture_mean (j : ℕ) (i : Fin 2) (hg : largeGirth ((mixture j).edges i) 1) :
    fraction ((mixture j).edges i) ((mixture j).signs i) 1 eighth eighth = 3/4 := by
  rw [on_girth _ _ (mixture j) (by decide) hg, mixture_quarter]
  norm_num [target, scale]

/-- No output on the triangle instance can clear the two-thirds
threshold, regardless of the one-layer angles. -/
theorem triangle_tail (j : ℕ) (β γ : Fin 1 → ℝ) :
    tail β γ (mixture j) (1 : Fin 2) (2/3) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [ite_eq_right]
  apply not_lt.mpr
  apply (div_le_iff₀ (by positivity)).mpr
  simp only [mixture, one_ne_zero, ite_false]
  apply (triangle_score (m := j+2) x).trans
  push_cast
  linarith

/-- Only the ring has the required girth. The contradiction for
the other outcome uses its actual score bound. -/
theorem rare_mass (j : ℕ) : girthMass (mixture j) 1 = rare j := by
  have hn : ¬largeGirth ((mixture j).edges (1 : Fin 2)) 1 := by
    intro hg
    have ht := fraction_tail eighth eighth (mixture j) (1 : Fin 2) (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [mixture_mean j 1 hg, triangle_tail] at ht
    norm_num at ht
  change (∑ i : Fin 2, if largeGirth ((mixture j).edges i) 1 then
    (mixture j).mass i else 0) = rare j
  rw [Fin.sum_univ_two, ite_eq_left (mixture_girth j), ite_eq_right hn, add_zero]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
