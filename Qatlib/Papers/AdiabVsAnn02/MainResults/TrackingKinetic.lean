/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingLayers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the finite spin matrix to its row comparison

Both neighboring edges are bounded in the same units at either
endpoint. The resulting quadratic-form estimate uses all weights,
including weights zero and n where the spin matrix has only one edge.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Matrix Real Finset Coherent
variable {n w : ℕ}

private theorem radius_sq (hn : 0 < n) (hw : w ≤ n) :
    ((n:ℝ)*radius n w)^2 = (w:ℝ)*((n:ℝ)-w)+n := by
  have hu := position_bounds hn hw
  have hp := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  rw [radius,mul_pow,sq_sqrt (add_nonneg hp (by positivity)),position]
  field_simp

private theorem edge_both (hw : w < n) :
    edge n w ≤ (n:ℝ)*radius n w ∧ edge n w ≤ (n:ℝ)*radius n (w+1) := by
  have hp : 0 < n := by omega
  have hz : 0 < (n:ℝ)-w := sub_pos.mpr (by exact_mod_cast hw)
  have hh : (w:ℝ)+1 ≤ n := by exact_mod_cast hw
  have hr (k : ℕ) : 0 ≤ (n:ℝ)*radius n k := by unfold radius; positivity
  have he : 0 ≤ edge n w := sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ he (hr _)).mp
    rw [radius_sq hp hw.le,edge,sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) w]
  · apply (sq_le_sq₀ he (hr _)).mp
    rw [radius_sq hp hw,edge,sq_sqrt (by positivity),Nat.cast_succ]
    linarith

private theorem lower_one (i : Fin n) :
    ((upper n)ᵀ *ᵥ (fun _ => 1)) i.succ = 1/2 * edge n i.val := by
  unfold mulVec dotProduct
  rw [sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [upper]
  · intro j _ hj
    have hh : j.val+1 ≠ i.succ.val := fun h => hj (Fin.ext (by simpa using h))
    simp only [transpose_apply,upper,of_apply,ite_eq_right hh,zero_mul]

/-- Bound the sum of spin couplings in each row, with the finite
one-site displacement retained. -/
theorem spin_row (i : Fin (n+1)) : ∑ j, spinSx n i j ≤ (n:ℝ)*radius n i.val := by
  have hh : 0 ≤ (n:ℝ)*radius n i.val := by unfold radius; positivity
  have hu : (upper n *ᵥ (fun _ => 1)) i ≤ 1/2 * ((n:ℝ)*radius n i.val) := by
    rw [upper_apply]
    split
    · rename_i h
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (edge_both h).1 (by norm_num)
    · positivity
  have hl : ((upper n)ᵀ *ᵥ (fun _ => 1)) i ≤ 1/2 * ((n:ℝ)*radius n i.val) := by
    cases i using Fin.cases with
    | zero =>
      have hz : ((upper n)ᵀ *ᵥ (fun _ => 1)) 0 = 0 := by simp [mulVec,dotProduct,upper]
      rw [hz]
      positivity
    | succ j =>
      rw [lower_one]
      exact mul_le_mul_of_nonneg_left (edge_both j.isLt).2 (by norm_num)
  have he : ∑ j, spinSx n i j = (spinSx n *ᵥ (fun _ => 1)) i := by
    simp [mulVec,dotProduct]
  rw [he,spin_split,add_mulVec,Pi.add_apply]
  linarith only [hu,hl]

/-- Total transverse spin is bounded by the expected row sum. -/
theorem spin_bound (v : Fin (n+1) → ℝ) :
    mean v (spinSx n) ≤ ∑ i, (v i)^2*((n:ℝ)*radius n i.val) := by
  let f := fun i j => (v i)^2 * spinSx n i j
  have hh (i j : Fin (n+1)) : 2*(v i*(spinSx n i j*v j)) ≤ f i j+f j i := by
    have hp : 0 ≤ spinSx n i j := by unfold spinSx; split; positivity; split <;> positivity
    have he : spinSx n j i = spinSx n i j := by simpa using (spinSx_isHermitian n).apply i j
    unfold f
    rw [he]
    linarith only [mul_nonneg hp (sq_nonneg (v i-v j))]
  have hs := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hh i j))
  simp only [sum_add_distrib,← mul_sum] at hs
  have he : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := sum_comm
  rw [he] at hs
  have hb : mean v (spinSx n) ≤ ∑ i, ∑ j, f i j := by
    unfold mean mulVec dotProduct
    linarith only [hs]
  apply hb.trans
  apply sum_le_sum
  intro i _
  unfold f
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (spin_row _) (sq_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
