/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMatchingFlow05.LayerBfs

/-!
# Layer-BFS costs with adjacency-list holes

[AmbainisSpalek2006], §2, p. 3, permits holes in an array of declared length
dᵥ. The per-row calculation in the proof of Theorem 1 on p. 4 can always be
summed in terms of the number of inspected slots. Distinct discoveries lie in
disjoint batches of vertices. This estimate does not assume that the full
arrays have total length bounded by the number of graph edges.
-/

public section
set_option autoImplicit false
open Qatlib.Papers.QMatchingFlow05.SearchTools

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

/-- Sum the printed vertex costs using the actual row widths. The distinct new vertices
discovered in disjoint processing rounds give the numerator budget without any
assumption on the number or arrangement of holes in the rows. -/
theorem layer_list_slot_budget {n f : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (processed : Fin f ↪ Fin n) (width : Fin n → ℕ) (found : Fin f → Finset (Fin n))
    (hd : ((Finset.univ : Finset (Fin f)) : Set (Fin f)).PairwiseDisjoint found) :
    let L := ∑ v, width (processed v)
    (∑ v, listVertexCost c (found v).card (width (processed v))) ≤
      2*c * Real.sqrt ((n : ℝ) * (L+f : ℕ)) := by
  classical
  dsimp only
  let a := fun v : Fin f => ((found v).card : ℝ)
  let d := fun v : Fin f => (width (processed v) : ℝ)
  let l := ∑ v, width (processed v)
  have ha : (∑ v, a v) ≤ n := by
    have h := (Finset.card_biUnion hd).symm.le.trans
      (Finset.card_le_univ ((Finset.univ : Finset (Fin f)).biUnion found))
    simpa [a] using (show (∑ v, ((found v).card : ℝ)) ≤ n by exact_mod_cast (by simpa using h : (∑ v, (found v).card) ≤ n))
  have hf : (f : ℝ) ≤ n := by exact_mod_cast (by simpa using Fintype.card_le_of_injective processed processed.injective : f ≤ n)
  have hwidth : (∑ v, d v) = (l : ℝ) := by dsimp [d,l]; push_cast; rfl
  have htotal : (∑ v, (d v+1)) = (l : ℝ)+f := by simp [Finset.sum_add_distrib,hwidth]
  have hab := sum_sqrt_mul_le a d (fun v => Nat.cast_nonneg _) (fun v => Nat.cast_nonneg _)
  have htail := sum_sqrt_mul_le (fun _ : Fin f => (1 : ℝ)) (fun v => d v + 1)
    (fun _ => zero_le_one) (fun v => by dsimp [d]; positivity)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, htotal] at htail
  have hfull : (∑ v, Real.sqrt (a v*d v)) ≤ Real.sqrt n * Real.sqrt ((l : ℝ)+f) := by
    refine hab.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hwidth]
    exact le_add_of_nonneg_right (Nat.cast_nonneg f)
  have hend : (∑ v, Real.sqrt (d v+1)) ≤ Real.sqrt n * Real.sqrt ((l : ℝ)+f) :=
    htail.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf) (Real.sqrt_nonneg _))
  show (∑ v, c*(Real.sqrt (a v*d v) + Real.sqrt (d v+1))) ≤ _
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  calc
    _ ≤ c * (Real.sqrt n * Real.sqrt ((l : ℝ)+f) + Real.sqrt n * Real.sqrt ((l : ℝ)+f)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfull hend) hc
    _ = _ := by dsimp [l]; push_cast; ring

end Qatlib.Papers.QMatchingFlow05.LayerBfs
