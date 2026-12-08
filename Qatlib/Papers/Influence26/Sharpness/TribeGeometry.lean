/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.TribeProbability
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# Convex separation of tribes fibers

[Turturean2026], §9.1. The real embedding uses the paper's 0/1 coordinates, so a positive
sign maps to 1. Blocking a column of all satisfied tribes produces explicit points in the
zero fiber. Their uniform barycenter attains the block-sum lower bound in the sup norm.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness
open scoped Classical BigOperators

/-- Real coordinate representation used to measure sup-norm distance between the fibers. -/
abbrev TribePoint (w m : ℕ) := Fin m × Fin w → ℝ

/-- A positive sign is stored as false, but maps to one in the real coordinates. -/
def tribeEmbed {w m : ℕ} (x : TribeInput w m) : TribePoint w m :=
  fun p => if x p.1 p.2 then 0 else 1

/-- Embedded inputs on which every tribe rejects. -/
def zeroFiber (w m : ℕ) : Set (TribePoint w m) :=
  {z | ∃ x : TribeInput w m, ¬HasTribe x ∧ z = tribeEmbed x}

/-- In a zero-fiber input each block has at least one zero in its real-coordinate embedding. -/
private theorem block_sum_rejected {w m : ℕ} (x : TribeInput w m) (hx : ¬HasTribe x) (t : Fin m) :
    (∑ j, tribeEmbed x (t,j)) ≤ (w:ℝ)-1 := by
  have hn : x t ≠ positiveBlock w := fun h => hx ⟨t,h⟩
  have hz : ∃ j, x t j = true := by
    by_contra! h
    apply hn
    funext j
    cases hj : x t j
    · rfl
    · exact (h j hj).elim
  obtain ⟨j,hj⟩ := hz
  have hpos : 0 < w := Nat.zero_lt_of_lt j.isLt
  calc
    _ = ∑ i ∈ Finset.univ.erase j, tribeEmbed x (t,i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => tribeEmbed x (t,i)) (Finset.mem_univ j)]
      simp [tribeEmbed,hj]
    _ ≤ ∑ _i ∈ Finset.univ.erase j, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [tribeEmbed]
      split <;> norm_num
    _ = _ := by
      simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt hpos)]

/-- The block-sum inequality extends to the entire convex hull of rejected inputs. -/
theorem block_sum_convex_zero {w m : ℕ} (t : Fin m) {z : TribePoint w m}
    (hz : z ∈ convexHull ℝ (zeroFiber w m)) : (∑ j, z (t,j)) ≤ (w:ℝ)-1 := by
  have hlin : IsLinearMap ℝ (fun v : TribePoint w m => ∑ j, v (t,j)) := by
    constructor
    · intro x y; simp [Finset.sum_add_distrib]
    · intro r x; simp [Finset.mul_sum]
  refine convexHull_min ?_ (convex_halfSpace_le hlin ((w:ℝ)-1)) hz
  rintro _ ⟨x, hx, rfl⟩
  exact block_sum_rejected x hx t

/-- Every accepting point has sup-norm distance at least 1/w from every point of the zero hull. -/
theorem tribes_hull_distance_lower {w m : ℕ} (hw : 0<w) (x : TribeInput w m)
    (hx : HasTribe x) (z : TribePoint w m) (hz : z ∈ convexHull ℝ (zeroFiber w m)) :
    1/(w:ℝ) ≤ dist (tribeEmbed x) z := by
  obtain ⟨t,ht⟩ := hx
  have hsum := block_sum_convex_zero t hz
  have hc (j : Fin w) : 1 - z (t,j) ≤ dist (tribeEmbed x) z := by
    calc
      _ ≤ |1 - z (t,j)| := le_abs_self _
      _ = ‖(tribeEmbed x-z) (t,j)‖ := by simp [tribeEmbed,ht,positiveBlock,Real.norm_eq_abs]
      _ ≤ ‖tribeEmbed x-z‖ := norm_le_pi_norm _ (t,j)
      _ = dist (tribeEmbed x) z := (dist_eq_norm _ _).symm
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  simp [Finset.sum_sub_distrib, nsmul_eq_mul] at hle
  rw [div_le_iff₀ (by positivity : (0:ℝ)<w)]
  nlinarith

/-- Change the selected column to a negative sign in each currently positive block. -/
def breakColumn {w m : ℕ} (x : TribeInput w m) (j : Fin w) : TribeInput w m :=
  fun t => if x t = positiveBlock w then Function.update (x t) j true else x t

/-- Breaking a column destroys every previously satisfied tribe and keeps rejected blocks fixed. -/
theorem breakColumn_rejects {w m : ℕ} (x : TribeInput w m) (j : Fin w) :
    ¬ HasTribe (breakColumn x j) := by
  rintro ⟨t,ht⟩
  by_cases h : x t = positiveBlock w
  · have he := congrFun ht j
    simp [breakColumn,h,positiveBlock] at he
  · rw [breakColumn, ite_eq_right h] at ht
    exact h ht

/-- The uniform barycenter of the w explicit rejecting vertices. -/
noncomputable def zeroBarycenter {w m : ℕ} (x : TribeInput w m) : TribePoint w m :=
  ∑ j, ((1:ℝ)/w) • tribeEmbed (breakColumn x j)

private theorem column_weights_sum {w : ℕ} (hw : 0<w) : (∑ _j : Fin w, (1:ℝ)/w) = 1 := by
  have hn : (w:ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, hn]

/-- The explicit barycenter belongs to the convex hull of zero-fiber embeddings. -/
theorem zeroBarycenter_mem {w m : ℕ} (hw : 0<w) (x : TribeInput w m) :
    zeroBarycenter x ∈ convexHull ℝ (zeroFiber w m) := by
  unfold zeroBarycenter
  apply (convex_convexHull ℝ (zeroFiber w m)).sum_mem (fun _ _ => by positivity) (column_weights_sum hw)
  intro j _
  exact subset_convexHull ℝ _ ⟨_,breakColumn_rejects x j,rfl⟩

private theorem coordinate_defect {w m : ℕ} (hw : 0<w) (x : TribeInput w m) (p : Fin m × Fin w) :
    tribeEmbed x p - zeroBarycenter x p = if x p.1 = positiveBlock w then (1:ℝ)/w else 0 := by
  have h :
      (∑ j : Fin w, (1/(w:ℝ))*(tribeEmbed x p - tribeEmbed (breakColumn x j) p)) =
        tribeEmbed x p - zeroBarycenter x p := by
    rw [show (∑ j : Fin w, (1/(w:ℝ))*(tribeEmbed x p - tribeEmbed (breakColumn x j) p)) =
      (∑ j : Fin w, ((1/(w:ℝ))*tribeEmbed x p)) -
      ∑ j : Fin w, ((1/(w:ℝ))*tribeEmbed (breakColumn x j) p) by simp [mul_sub, Finset.sum_sub_distrib]]
    rw [← Finset.sum_mul, column_weights_sum hw, one_mul]
    simp [zeroBarycenter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h]
  by_cases hp : x p.1 = positiveBlock w
  · have hv (j : Fin w) :
        1/(w:ℝ)*(tribeEmbed x p - tribeEmbed (breakColumn x j) p) =
          (if j=p.2 then 1/(w:ℝ) else 0) := by
      by_cases hj : j=p.2
      · simp [tribeEmbed,breakColumn,hp,hj,positiveBlock]
      · simp [tribeEmbed,breakColumn,hp,positiveBlock,Function.update_of_ne (Ne.symm hj),hj]
    simp only [ite_eq_left hp]
    simp_rw [hv]
    simp
  · simp [tribeEmbed,breakColumn,hp]

/-- The canonical barycenter is at most 1/w away in the actual sup norm. -/
theorem dist_zeroBarycenter_le {w m : ℕ} (hw : 0<w) (x : TribeInput w m) :
    dist (tribeEmbed x) (zeroBarycenter x) ≤ 1/(w:ℝ) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1:ℝ)/w)]
  intro p
  change ‖tribeEmbed x p - zeroBarycenter x p‖ ≤ _
  rw [coordinate_defect hw,Real.norm_eq_abs]
  split <;> simp

/-- The distance from every accepting input to the zero hull is exactly 1/w, attained
at the explicit barycenter of its broken-column inputs. -/
theorem tribes_hull_distance_attained {w m : ℕ} (hw : 0<w) (x : TribeInput w m) (hx : HasTribe x) :
    zeroBarycenter x ∈ convexHull ℝ (zeroFiber w m) ∧
      dist (tribeEmbed x) (zeroBarycenter x) = 1/(w:ℝ) ∧
      ∀ z ∈ convexHull ℝ (zeroFiber w m), 1/(w:ℝ) ≤ dist (tribeEmbed x) z := by
  have hmem := zeroBarycenter_mem hw x
  exact ⟨hmem, le_antisymm (dist_zeroBarycenter_le hw x)
    (tribes_hull_distance_lower hw x hx _ hmem), tribes_hull_distance_lower hw x hx⟩

end Qatlib.Papers.Influence26.Sharpness
