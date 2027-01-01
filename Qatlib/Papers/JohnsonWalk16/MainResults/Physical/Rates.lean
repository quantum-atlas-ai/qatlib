/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Relabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Radial action with distance increasing away from the mark

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
variable {n k d : ℕ} {u v w : JohnsonVertex n k}

open JohnsonBridge

/-- The sum of a radial profile over the actual neighbors. -/
def radial (v w : JohnsonVertex n k) (f : ℕ → ℝ) :=
  ∑ u : JohnsonVertex n k, if exchangeDistance v u = 1 then f (exchangeDistance u w) else 0

/-- Relabeling converts the marked adjacency row to its canonical overlap form. -/
theorem relabel_row (w : JohnsonVertex n k) (x : Vertex n k) (f : ℕ → ℝ) :
    radial (move w x) w f =
      ∑ y ∈ neighbors x, f (k - johnsonLayer y) := by
  unfold radial neighbors
  rw [← Equiv.sum_comp (move w),Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have ha : exchangeDistance (move w x) (move w y) = 1 ↔ (graph n k).Adj x y :=
    move_adj w x y
  rw [move_layer]
  simp only [ha,distanceLayer]

/-- A radial adjacency row in the distance convention of Section 3.
The first term vanishes at zero and the last at the outermost layer. -/
theorem row (hn : 2*k ≤ n) (v w : JohnsonVertex n k) (f : ℕ → ℝ) :
    let i := exchangeDistance v w
    radial v w f = (i:ℝ)^2 * f (i-1) + i*((n:ℝ)-2*i) * f i +
      ((k:ℝ)-i)*(n-k-(i:ℝ)) * f (i+1) := by
  obtain ⟨x,rfl⟩ := (move w).surjective v
  dsimp only
  rw [relabel_row,move_layer]
  have h := layer_neighbor_sum x (fun j => f (k-j))
  rw [h]
  have hl := johnson_layer_le x
  have ht : k - (johnsonLayer x + 1) = k - johnsonLayer x - 1 := by omega
  unfold distanceLayer johnsonBirthRate johnsonDeathRate johnsonSameRate
  rw [ht]
  by_cases hz : johnsonLayer x = 0
  · rw [hz]
    simp only [Nat.sub_zero,Nat.cast_mul,Nat.cast_zero,zero_mul,zero_add]
    rw [Nat.cast_sub (by omega : k ≤ n-k),Nat.cast_sub (by omega : k ≤ n)]
    ring
  · rw [show k - (johnsonLayer x - 1) = k - johnsonLayer x + 1 by omega]
    push_cast [Nat.cast_sub hl,Nat.cast_sub (by omega : k-johnsonLayer x ≤ n-k),
      Nat.cast_sub (by omega : k ≤ n)]
    ring

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
