/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Phase geometry of complex rays

The chordal distance minimizes the inner-product-space norm over unit scalar phases.
The optimizer makes the overlap real and nonnegative, including at zero overlap.
The Wootters angle uses the undoubled convention for unit vectors. The results apply
in particular to finite complex coordinate spaces with their Euclidean norm.
-/

@[expose] public section

namespace Qatlib.Foundations.PureStateMath.RayDistance.PhaseGeometry

open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The conjugate of the normalized overlap, with phase one at zero overlap. -/
noncomputable def aligningPhase (u v : E) : ℂ :=
  if ⟪u, v⟫_ℂ = 0 then 1 else conj ⟪u, v⟫_ℂ / (‖⟪u, v⟫_ℂ‖ : ℂ)

/-- The aligning phase has modulus one even for orthogonal vectors. -/
theorem norm_aligning_phase (u v : E) : ‖aligningPhase u v‖ = 1 := by
  unfold aligningPhase
  split
  · exact norm_one
  · rename_i h
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr h)

/-- The aligned overlap is the nonnegative modulus of the original overlap. -/
theorem inner_aligning_phase (u v : E) :
    ⟪u, aligningPhase u v • v⟫_ℂ = (‖⟪u, v⟫_ℂ‖ : ℂ) := by
  rw [inner_smul_right, aligningPhase]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
      Complex.ofReal_pow, pow_two]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

/-- The Euclidean distance to the explicitly phase-aligned representative. -/
noncomputable def rayDistance (u v : E) : ℝ :=
  ‖u - aligningPhase u v • v‖

/-- The squared chordal distance expressed through the overlap and the two vector norms. -/
theorem ray_distance_sq (u v : E) :
    rayDistance u v ^ 2 = ‖u‖ ^ 2 - 2 * ‖⟪u, v⟫_ℂ‖ + ‖v‖ ^ 2 := by
  simp only [rayDistance, norm_sub_sq (𝕜 := ℂ), norm_smul, norm_aligning_phase, one_mul,
    inner_aligning_phase]
  rfl

/-- For unit vectors the squared chordal distance is twice the overlap deficit. -/
theorem ray_distance_sq_of_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rayDistance u v ^ 2 = 2 * (1 - ‖⟪u, v⟫_ℂ‖) := by
  rw [ray_distance_sq, hu, hv]
  ring

/-- The aligned distance is the attained minimum over all unit scalar phases. -/
theorem is_least_ray_distance (u v : E) :
    IsLeast {d : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ d = ‖u - z • v‖} (rayDistance u v) := by
  refine ⟨⟨aligningPhase u v, norm_aligning_phase u v, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := Complex.re_le_norm (z * ⟪u, v⟫_ℂ)
  rw [norm_mul, hz, one_mul] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change rayDistance u v ^ 2 ≤ ‖u - z • v‖ ^ 2
  rw [ray_distance_sq, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hz, one_mul]
  change _ ≤ ‖u‖ ^ 2 - 2 * (z * ⟪u, v⟫_ℂ).re + ‖v‖ ^ 2
  linarith

/-- Taking any unit phase can only increase the distance from the optimum. -/
theorem ray_distance_le (u v : E) {z : ℂ} (hz : ‖z‖ = 1) :
    rayDistance u v ≤ ‖u - z • v‖ :=
  (is_least_ray_distance u v).2 ⟨z, hz, rfl⟩

/-- Chordal distance is symmetric. -/
theorem ray_distance_symm (u v : E) : rayDistance u v = rayDistance v u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change rayDistance u v ^ 2 = rayDistance v u ^ 2
  rw [ray_distance_sq, ray_distance_sq, norm_inner_symm (𝕜 := ℂ) u v]
  ring

/-- The chordal distance vanishes precisely for representatives related by a unit phase. -/
theorem ray_distance_eq_zero_iff (u v : E) :
    rayDistance u v = 0 ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ u = z • v := by
  constructor
  · intro h
    exact ⟨_, norm_aligning_phase u v, sub_eq_zero.mp (norm_eq_zero.mp h)⟩
  · rintro ⟨z, hz, h⟩
    exact le_antisymm ((ray_distance_le u v hz).trans (by rw [← h, sub_self, norm_zero]))
      (norm_nonneg _)

/-- Composing the two aligning phases gives the chordal triangle inequality. -/
theorem ray_distance_triangle (u v w : E) :
    rayDistance u w ≤ rayDistance u v + rayDistance v w := by
  let a := aligningPhase u v
  let b := aligningPhase v w
  have ha : ‖a‖ = 1 := norm_aligning_phase u v
  have hb : ‖b‖ = 1 := norm_aligning_phase v w
  have hab : ‖a * b‖ = 1 := by rw [norm_mul, ha, hb, mul_one]
  calc
    rayDistance u w ≤ ‖u - (a * b) • w‖ := ray_distance_le u w hab
    _ = ‖(u - a • v) + a • (v - b • w)‖ := by rw [smul_sub, mul_smul]; abel_nf
    _ ≤ ‖u - a • v‖ + ‖a • (v - b • w)‖ := norm_add_le _ _
    _ = rayDistance u v + rayDistance v w := by
      simp only [norm_smul, ha, one_mul, rayDistance, a, b]

/-- Every complex linear isometry preserves ray distance, in particular every unitary. -/
theorem ray_distance_isometry (U : E →ₗᵢ[ℂ] F) (u v : E) :
    rayDistance (U u) (U v) = rayDistance u v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change rayDistance (U u) (U v) ^ 2 = rayDistance u v ^ 2
  rw [ray_distance_sq, ray_distance_sq, U.norm_map, U.norm_map, U.inner_map_map]

/-- The chordal distance depends only on the rays of its unit representatives. -/
theorem ray_distance_unit_smul (u v : E) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    rayDistance (a • u) (b • v) = rayDistance u v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change rayDistance (a • u) (b • v) ^ 2 = rayDistance u v ^ 2
  simp only [ray_distance_sq, norm_smul, inner_smul_left, inner_smul_right, norm_mul,
    RCLike.norm_conj, ha, hb, one_mul]

/-- Normalization scales a nonzero vector to norm one. -/
theorem norm_normalize {u : E} (hu : u ≠ 0) : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- Normalizing two nonzero vectors costs at most twice their perturbation divided by the
reference norm. -/
theorem normalize_sub_le {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsplit : (‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v =
      (‖u‖⁻¹ : ℝ) • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), Real.norm_eq_abs]
  have h : |(‖u‖⁻¹ - ‖v‖⁻¹ : ℝ)| * ‖v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    have he : (‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) * ‖v‖ = (‖v‖ - ‖u‖) / ‖u‖ := by
      field_simp [hnu.ne', hnv.ne']
    calc
      _ = |(‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) * ‖v‖| := by rw [abs_mul, abs_of_pos hnv]
      _ = _ := by rw [he, abs_div, abs_of_pos hnu]
  rw [h, ← div_eq_inv_mul, ← add_div]
  apply div_le_div_of_nonneg_right _ hnu.le
  have hb := abs_norm_sub_norm_le u v
  rw [abs_sub_comm] at hb
  linarith

/-- The undoubled Wootters angle of two unit states, from their actual complex overlap. -/
noncomputable def woottersAngle (u v : E) : ℝ :=
  Real.arccos ‖⟪u, v⟫_ℂ‖

/-- For unit states the cosine of the Wootters angle is exactly the overlap modulus. -/
theorem cos_wootters_angle {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (woottersAngle u v) = ‖⟪u, v⟫_ℂ‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hu, hv, mul_one] at h
  exact Real.cos_arccos (by linarith [norm_nonneg ⟪u, v⟫_ℂ]) h

end Qatlib.Foundations.PureStateMath.RayDistance.PhaseGeometry
