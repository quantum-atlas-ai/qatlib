/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WeldedTree26.MainResults.PathSuccessBound
import Qatlib.Papers.WeldedTree26.MainResults.PlacementStability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Welded-tree lower-bound consumer tests

An ordinary module uses the public estimates on a unit state, a nonzero placement
with a genuine matching correction, and a positive-success path instance.
-/

namespace QatlibTests.WeldedTree26

open Qatlib.Papers.WeldedTree26.MainResults
open Qatlib.Papers.WeldedTree26.MainResults

private noncomputable def correction : ℂ →L[ℂ] ℂ :=
  (3 / 4 : ℝ) • ContinuousLinearMap.id ℂ ℂ

private abbrev State := EuclideanSpace ℂ (Fin 2)

private noncomputable def firstAxis : Submodule ℂ State :=
  Submodule.span ℂ {EuclideanSpace.single 0 1}

/-- Multiplication by three quarters moves a unit placement by at most one quarter. -/
private theorem corrected_unit_placement :
    ‖(1 : ℂ) - correction 1‖ ≤ (1 / 4 : ℝ) := by
  let I := ContinuousLinearMap.id ℂ ℂ
  have hcorr : ‖ContinuousLinearMap.id ℂ ℂ - correction‖ ≤ (1 / 4 : ℝ) := by
    have hsub : I - correction = (1 / 4 : ℝ) • I := calc
      _ = (1 : ℝ) • I - (3 / 4 : ℝ) • I := by simp [I, correction]
      _ = ((1 : ℝ) - (3 / 4 : ℝ)) • I := (sub_smul (1 : ℝ) (3 / 4 : ℝ) I).symm
      _ = _ := by norm_num
    change ‖I - correction‖ ≤ _
    rw [hsub, norm_smul]
    norm_num [I, Real.norm_eq_abs]
  simpa using placement_displacement_le (ContinuousLinearMap.id ℂ ℂ) correction
    (by simp) (τ := 0) (by norm_num) hcorr (f := 1) (by simp)

/-- The second coordinate survives the removal of the nonzero first-coordinate
collision subspace and has a bounded preimage. -/
private theorem collision_free_coordinate_has_preimage :
    ∃ f ∈ firstAxisᗮ, firstAxisᗮ.starProjection f = EuclideanSpace.single 1 1 ∧ ‖f‖ ≤ 2 := by
  let h : State := EuclideanSpace.single 1 1
  have hh : h ∈ firstAxisᗮ := by
    rw [firstAxis, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [h, EuclideanSpace.inner_single_left]
  have hh' := firstAxisᗮ.starProjection_eq_self_iff.mpr hh
  obtain ⟨f, hf, heq, hnorm⟩ :=
    placement_exists_bounded_preimage ⊤ firstAxis le_top firstAxisᗮ.starProjection
      (fun _ hx => firstAxis.starProjection_orthogonal_apply_eq_zero hx)
      (fun x hx => by rw [firstAxisᗮ.starProjection_eq_self_iff.mpr hx.2, sub_self, norm_zero]
                      positivity)
      (h := h) ⟨h, by simp, hh'⟩
  exact ⟨f, hf.2, heq, by simpa [h] using hnorm⟩

/-- A unit state in the first coordinate lies in the recording projection and
satisfies the public estimate with positive verification and leakage budgets. -/
private theorem unit_state_recording_bound :
    (3 / 4 : ℝ) ≤ 1 / 16 + (1 / 4 + 1) ^ 2 := by
  let ψ : State := EuclideanSpace.single 0 1
  have hψ : ψ ∈ firstAxis := Submodule.subset_span (Set.mem_singleton _)
  have hfix := firstAxis.starProjection_eq_self_iff.mpr hψ
  have hunit : ‖ψ‖ = 1 := by simp [ψ]
  refine path_success_le_of_recording firstAxis firstAxis.starProjection
    firstAxis.starProjection_norm_le ψ hunit ?_ ?_ ?_
  · rw [hfix, sub_self, norm_zero]
    norm_num
  · calc
      _ ≤ ‖firstAxis.starProjection‖ * ‖firstAxis.starProjection‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul firstAxis.starProjection_norm_le
        firstAxis.starProjection_norm_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  · rw [hfix, hunit]
    norm_num

/-- At size two and one query, positive verifier error and leakage satisfy the uniform
input estimates and give the sixth-power upper bound on success. -/
private theorem two_level_path_bound :
    ∀ n q : ℕ, n = 2 ∧ q = 1 → (1 / 2 : ℝ) ≤
      5 * ((n : ℝ) + 2) ^ 4 * (q : ℝ) ^ 6 / paperN n ^ (1 / 2 : ℝ) := by
  have hhalf : paperN 2 ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
    rw [Real.rpow_neg (paperN_pos 2).le, ← Real.sqrt_eq_rpow]
    rw [show paperN 2 = (2 : ℝ) ^ (2 : ℕ) from rfl,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  intro n q h
  have hbound := path_success_le_sixth_power (fun _ _ => 1 / 2)
    (fun n q => n = 2 ∧ q = 1) (fun _ _ => 1 / 4) (fun _ _ => 1 / 2)
    (A := 1) (B := 1) (C := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rintro _ _ ⟨rfl, rfl⟩; norm_num [hhalf])
    (by rintro _ _ ⟨rfl, rfl⟩; norm_num [hhalf])
    (by intros; norm_num)
    (by
      intro n q _
      have hnonneg : 0 ≤ 1 * (q : ℝ) * pathS n q ^ 2 * paperN n ^ (-(1 / 4 : ℝ)) := by
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (paperN_pos n).le _)
      nlinarith [sq_nonneg (1 * (q : ℝ) * pathS n q ^ 2 * paperN n ^ (-(1 / 4 : ℝ)))])
    n q (by omega) h
  norm_num at hbound
  exact hbound

/-- The uniform query estimate applies at positive success on the size-two witness. -/
private theorem two_level_query_bound :
    ∃ c : ℝ, 0 < c ∧ c * paperN 2 ^ (1 / 12 : ℝ) / (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
  obtain ⟨c, hc, h⟩ := query_lower_bound_of_path_success (fun _ _ => 1 / 2)
    (fun n q => n = 2 ∧ q = 1) (C := 5) (s := 1 / 2) (by norm_num) (by norm_num)
    two_level_path_bound
  have hsize : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
  exact ⟨c, hc, by simpa only [hsize, Nat.cast_one] using h 2 1 ⟨rfl, rfl⟩ le_rfl⟩

end QatlibTests.WeldedTree26
