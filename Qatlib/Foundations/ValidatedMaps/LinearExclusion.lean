/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-!
# Certified linear exclusion

A zero of a residual map in a translated region imposes norm and directional inequalities on
the residual at the center. Each inequality uses one perturbation for all residual coordinates.
For a ball the directional bound uses the norm of the composed linear functional. For a coordinate
box it uses the sum of the absolute coefficients of that same functional times the box radii.
-/

@[expose] public section

namespace Qatlib.Foundations.ValidatedMaps

open scoped BigOperators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The exact error after subtracting the center residual and a proposed linearization. -/
def linearizationRemainder (F : X → Y) (c : X) (A : X →L[ℝ] Y) (x : X) : Y :=
  F (c + x) - F c - A x

/-- At a zero, the linearized displacement and the exact remainder cancel the center residual. -/
theorem neg_residual_eq_of_root {F : X → Y} {c x : X} (A : X →L[ℝ] Y)
    (hx : F (c + x) = 0) :
    -F c = A x + linearizationRemainder F c A x := by
  rw [linearizationRemainder, hx, zero_sub]
  abel

/-- An upper bound on the image of a root displacement combines with the certified remainder
to bound the center residual. -/
private theorem residual_norm_le_of_root {F : X → Y} {c x : X} (A : X →L[ℝ] Y)
    {b ε : ℝ} (hz : F (c + x) = 0) (hb : ‖A x‖ ≤ b)
    (he : ‖linearizationRemainder F c A x‖ ≤ ε) :
    ‖F c‖ ≤ b + ε := by
  calc
    ‖F c‖ = ‖A x + linearizationRemainder F c A x‖ := by
      rw [← neg_residual_eq_of_root A hz, norm_neg]
    _ ≤ ‖A x‖ + ‖linearizationRemainder F c A x‖ := norm_add_le _ _
    _ ≤ b + ε := add_le_add hb he

/-- Every zero in the radius-`r` ball with remainder bounded by `ε` satisfies the residual norm
bound. -/
theorem residual_norm_le_of_ball_root {F : X → Y} {c x : X} (A : X →L[ℝ] Y)
    {r ε : ℝ} (hz : F (c + x) = 0) (hx : ‖x‖ ≤ r)
    (he : ‖linearizationRemainder F c A x‖ ≤ ε) :
    ‖F c‖ ≤ ‖A‖ * r + ε :=
  residual_norm_le_of_root A hz (A.le_opNorm_of_le hx) he

/-- A certified bound on the directional linear term gives a necessary directional inequality
at a zero, including the operator norm cost of the certified remainder. -/
theorem directional_residual_le_of_root {F : X → Y} {c x : X} (A : X →L[ℝ] Y)
    (d : Y →L[ℝ] ℝ) {b ε : ℝ} (hz : F (c + x) = 0)
    (hb : ‖d (A x)‖ ≤ b) (he : ‖linearizationRemainder F c A x‖ ≤ ε) :
    |d (F c)| ≤ b + ‖d‖ * ε := by
  have hc := congrArg d (neg_residual_eq_of_root A hz)
  rw [map_neg, map_add] at hc
  calc
    |d (F c)| = ‖d (A x) + d (linearizationRemainder F c A x)‖ := by
      rw [← hc, norm_neg, Real.norm_eq_abs]
    _ ≤ ‖d (A x)‖ + ‖d (linearizationRemainder F c A x)‖ := norm_add_le _ _
    _ ≤ b + ‖d‖ * ε := add_le_add hb (d.le_opNorm_of_le he)

/-- The composed direction bounds the contribution of a single shared ball perturbation. -/
theorem directional_residual_le_of_ball_root {F : X → Y} {c x : X} (A : X →L[ℝ] Y)
    (d : Y →L[ℝ] ℝ) {r ε : ℝ} (hz : F (c + x) = 0)
    (hx : ‖x‖ ≤ r) (he : ‖linearizationRemainder F c A x‖ ≤ ε) :
    |d (F c)| ≤ ‖d.comp A‖ * r + ‖d‖ * ε :=
  directional_residual_le_of_root A d hz ((d.comp A).le_opNorm_of_le hx) he

/-- Either a norm violation or a directional violation excludes every candidate in the ball
with the stated certified remainder bound. -/
theorem excludes_ball_of_bound_violation (F : X → Y) (c : X) (A : X →L[ℝ] Y)
    (d : Y →L[ℝ] ℝ) {r ε : ℝ}
    (hcert : ∀ x, ‖x‖ ≤ r → ‖linearizationRemainder F c A x‖ ≤ ε)
    (hbad : ‖A‖ * r + ε < ‖F c‖ ∨
      ‖d.comp A‖ * r + ‖d‖ * ε < |d (F c)|) :
    ∀ x, ‖x‖ ≤ r → F (c + x) ≠ 0 := by
  intro x hx hz
  rcases hbad with hn | hd
  · exact (not_lt_of_ge (residual_norm_le_of_ball_root A hz hx (hcert x hx))) hn
  · exact (not_lt_of_ge (directional_residual_le_of_ball_root A d hz hx (hcert x hx))) hd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of the weighted column norms bounds the image of a coordinate box. For a real
functional this is its directional support bound. -/
noncomputable def boxImageBound (A : (ι → ℝ) →L[ℝ] Y) (r : ι → ℝ) : ℝ :=
  ∑ i, ‖A (Pi.single i 1)‖ * r i

/-- A displacement in the box has image norm bounded by the weighted column norms. -/
theorem norm_apply_le_box_image_bound (A : (ι → ℝ) →L[ℝ] Y) {r x : ι → ℝ}
    (hx : ∀ i, |x i| ≤ r i) : ‖A x‖ ≤ boxImageBound A r := by
  have hsum : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hAx : A x = ∑ i, x i • A (Pi.single i 1) := by
    calc
      A x = A (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg A hsum.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hAx, boxImageBound]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

/-- A zero in the box imposes a bound on the center residual norm. -/
theorem residual_norm_le_of_box_root {F : (ι → ℝ) → Y} {c x : ι → ℝ}
    (A : (ι → ℝ) →L[ℝ] Y) {r : ι → ℝ} {ε : ℝ}
    (hz : F (c + x) = 0) (hx : ∀ i, |x i| ≤ r i)
    (he : ‖linearizationRemainder F c A x‖ ≤ ε) :
    ‖F c‖ ≤ boxImageBound A r + ε :=
  residual_norm_le_of_root A hz (norm_apply_le_box_image_bound A hx) he

/-- A zero inside the coordinate box satisfies the directional support inequality for the
composed functional and the certified remainder bound. -/
theorem directional_residual_le_of_box_root {F : (ι → ℝ) → Y} {c x : ι → ℝ}
    (A : (ι → ℝ) →L[ℝ] Y) (d : Y →L[ℝ] ℝ) {r : ι → ℝ} {ε : ℝ}
    (hz : F (c + x) = 0) (hx : ∀ i, |x i| ≤ r i)
    (he : ‖linearizationRemainder F c A x‖ ≤ ε) :
    |d (F c)| ≤ boxImageBound (d.comp A) r + ‖d‖ * ε :=
  directional_residual_le_of_root A d hz
    (by simpa only [ContinuousLinearMap.comp_apply] using
      norm_apply_le_box_image_bound (d.comp A) hx) he

/-- A strict certified norm or directional violation excludes every candidate in the box. -/
theorem excludes_box_of_bound_violation (F : (ι → ℝ) → Y) (c : ι → ℝ)
    (A : (ι → ℝ) →L[ℝ] Y) (d : Y →L[ℝ] ℝ) {r : ι → ℝ} {ε : ℝ}
    (hcert : ∀ x, (∀ i, |x i| ≤ r i) → ‖linearizationRemainder F c A x‖ ≤ ε)
    (hbad : boxImageBound A r + ε < ‖F c‖ ∨
      boxImageBound (d.comp A) r + ‖d‖ * ε < |d (F c)|) :
    ∀ x, (∀ i, |x i| ≤ r i) → F (c + x) ≠ 0 := by
  intro x hx hz
  rcases hbad with hn | hd
  · exact (not_lt_of_ge (residual_norm_le_of_box_root A hz hx (hcert x hx))) hn
  · exact (not_lt_of_ge (directional_residual_le_of_box_root A d hz hx (hcert x hx))) hd

end Qatlib.Foundations.ValidatedMaps
