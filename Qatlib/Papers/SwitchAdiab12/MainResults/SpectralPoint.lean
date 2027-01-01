/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SwitchModel
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

/-!
# An isolated energy in an arbitrary Hilbert space

Assumption I.1 of [ElgartHagedorn2012SwitchAdiab] allows infinite
degeneracy. We use the real spectrum of a bounded self-adjoint operator
and the real continuous functional calculus. The spectral projection and
reduced inverse are determined by the operator and energy alone.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An actual spectral value e with a positive lower bound g on its distance
from every other spectral value of the bounded self-adjoint Hamiltonian H. -/
structure Isolated (H : (E →L[ℂ] E)) (e g : ℝ) : Prop where
  /-- The Hamiltonian is self-adjoint in the Hilbert inner product. -/
  hermitian : IsSelfAdjoint H
  /-- The chosen energy belongs to the real spectrum. -/
  mem : e ∈ spectrum ℝ H
  /-- The certified gap is strictly positive. -/
  positive : 0 < g
  /-- Every other real spectral value lies at distance at least g from e. -/
  separated : ∀ x ∈ spectrum ℝ H, x ≠ e → g ≤ |x - e|

/-- Functional calculus for the indicator of a singleton. At an isolated energy e
this gives the orthogonal projection onto its full eigenspace. -/
def proj (H : (E →L[ℂ] E)) (e : ℝ) : (E →L[ℂ] E) :=
  cfc (fun x : ℝ => if x = e then (1 : ℝ) else 0) H

/-- The inverse of H − e on the complementary spectrum, extended by zero at e. -/
def reduced (H : (E →L[ℂ] E)) (e : ℝ) : (E →L[ℂ] E) :=
  cfc (fun x : ℝ => (x - e)⁻¹) H

/-- Subtraction of the selected scalar energy from the Hamiltonian. -/
def shifted (H : (E →L[ℂ] E)) (e : ℝ) : (E →L[ℂ] E) := H - e • (1 : (E →L[ℂ] E))

namespace Isolated

variable {H : (E →L[ℂ] E)} {e g : ℝ}

private theorem at_point (h : Isolated H e g) (f : ℝ → ℝ) :
    ContinuousWithinAt f (spectrum ℝ H) e := by
  refine (continuousWithinAt_const (b := f e)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds e h.positive)] with x hx hb
  rw [Metric.mem_ball, Real.dist_eq] at hb
  have he : x = e := by
    by_contra hn
    exact hb.not_ge (h.separated x hx hn)
  exact congrArg f he

private theorem cont_index (h : Isolated H e g) :
    ContinuousOn (fun x : ℝ => if x = e then (1 : ℝ) else 0) (spectrum ℝ H) := by
  intro x hx
  by_cases he : x = e
  · subst x
    exact h.at_point _
  refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [he])
  filter_upwards [(eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds] with y hy
  simp [hy]

private theorem cont_inverse (h : Isolated H e g) :
    ContinuousOn (fun x : ℝ => (x - e)⁻¹) (spectrum ℝ H) := by
  intro x hx
  by_cases he : x = e
  · subst x
    exact h.at_point _
  exact (continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr he)

private theorem cfc_shifted (h : Isolated H e g) :
    cfc (fun x : ℝ => x - e) H = shifted H e := by
  rw [cfc_sub (fun x : ℝ => x) (fun _ => e) H, cfc_id' ℝ H h.hermitian,
    cfc_const e H h.hermitian, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The singleton projection is self-adjoint in the original Hilbert space. -/
theorem selfadjoint (H : (E →L[ℂ] E)) (e : ℝ) : IsSelfAdjoint (proj H e) :=
  cfc_predicate (fun x : ℝ => if x = e then (1 : ℝ) else 0) H

/-- The singleton spectral projection is idempotent at an isolated energy. -/
theorem idempotent (h : Isolated H e g) : proj H e * proj H e = proj H e := by
  unfold proj
  rw [← cfc_mul _ _ _ h.cont_index h.cont_index]
  apply cfc_congr
  intro x _
  by_cases hx : x = e <;> simp [hx]

/-- Membership of e in the spectrum makes the projection nonzero with norm one. -/
theorem proj_norm (h : Isolated H e g) : ‖proj H e‖ = 1 := by
  apply le_antisymm
  · apply norm_cfc_le zero_le_one
    intro x _
    by_cases hx : x = e <;> simp [hx]
  · simpa only [↓reduceIte, norm_one, proj] using
      norm_apply_le_norm_cfc _ H h.mem h.cont_index h.hermitian

/-- The reduced inverse has operator norm at most the reciprocal certified gap. -/
theorem reduced_le (h : Isolated H e g) : ‖reduced H e‖ ≤ g⁻¹ := by
  apply norm_cfc_le (inv_nonneg.mpr h.positive.le)
  intro x hx
  rw [norm_inv, Real.norm_eq_abs]
  by_cases he : x = e
  · simpa [he] using inv_nonneg.mpr h.positive.le
  simpa only [one_div] using one_div_le_one_div_of_le h.positive (h.separated x hx he)

/-- The Hamiltonian shifted by e vanishes on the spectral projection. -/
theorem shift_proj (h : Isolated H e g) : shifted H e * proj H e = 0 := by
  unfold proj
  rw [← h.cfc_shifted, ← cfc_mul _ _ H (by fun_prop) h.cont_index, ← cfc_const_zero ℝ H]
  apply cfc_congr
  intro x _
  by_cases hx : x = e <;> simp [hx]

/-- The spectral projection annihilates the range of H − e. -/
theorem proj_shift (h : Isolated H e g) : proj H e * shifted H e = 0 := by
  rw [← h.cfc_shifted, proj, (cfc_commute_cfc _ _ H).eq, h.cfc_shifted]
  exact h.shift_proj

/-- The reduced inverse followed by H − e is the complementary projection. -/
theorem shift_reduced (h : Isolated H e g) : shifted H e * reduced H e = (1 : (E →L[ℂ] E)) - proj H e := by
  unfold reduced proj
  rw [← h.cfc_shifted, ← cfc_mul _ _ H (by fun_prop) h.cont_inverse,
    ← cfc_const_one ℝ H h.hermitian, ← cfc_sub _ _ H continuousOn_const h.cont_index]
  apply cfc_congr
  intro x _
  by_cases hx : x = e
  · simp [hx]
  · simp [hx, sub_ne_zero.mpr hx]

/-- Applying the reduced inverse after H − e gives the same complementary projection. -/
theorem reduced_shift (h : Isolated H e g) : reduced H e * shifted H e = (1 : (E →L[ℂ] E)) - proj H e := by
  rw [← h.cfc_shifted, reduced, (cfc_commute_cfc _ _ H).eq, h.cfc_shifted]
  exact h.shift_reduced

/-- The reduced inverse has zero block on the eigenspace. -/
theorem reduced_proj (h : Isolated H e g) : reduced H e * proj H e = 0 := by
  unfold reduced proj
  rw [← cfc_mul _ _ H h.cont_inverse h.cont_index, ← cfc_const_zero ℝ H]
  apply cfc_congr
  intro x _
  by_cases hx : x = e <;> simp [hx]

/-- The range of the reduced inverse lies in the complement of the eigenspace. -/
theorem proj_reduced (h : Isolated H e g) : proj H e * reduced H e = 0 := by
  rw [proj, reduced, (cfc_commute_cfc _ _ H).eq]
  exact h.reduced_proj

/-- The reflection that changes sign on the isolated eigenspace is contractive. -/
theorem reflection_le (h : Isolated H e g) :
    ‖(1 : E →L[ℂ] E) - (2 : ℝ) • proj H e‖ ≤ 1 := by
  unfold proj
  rw [← cfc_const_one ℝ H h.hermitian, ← cfc_smul _ _ H h.cont_index,
    ← cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => (2 : ℝ) • (if x = e then (1 : ℝ) else 0))
      H continuousOn_const (h.cont_index.const_smul (2 : ℝ))]
  apply norm_cfc_le zero_le_one
  intro x _
  by_cases hx : x = e <;> norm_num [hx]

/-- Retain the eigenspace and scale the reduced inverse by the gap. The combined
operator remains contractive on the full Hilbert space. -/
theorem combined_le (h : Isolated H e g) : ‖proj H e + g • reduced H e‖ ≤ 1 := by
  unfold proj reduced
  rw [← cfc_smul _ _ H h.cont_inverse,
    ← cfc_add H _ (fun x : ℝ => g • (x - e)⁻¹) h.cont_index (h.cont_inverse.const_smul g)]
  apply norm_cfc_le zero_le_one
  intro x hx
  by_cases he : x = e
  · simp [he]
  simp only [ite_eq_right he, zero_add, smul_eq_mul, Real.norm_eq_abs, ← div_eq_mul_inv,
    abs_div, abs_of_pos h.positive]
  exact (div_le_one (lt_of_lt_of_le h.positive (h.separated x hx he))).mpr (h.separated x hx he)

end Isolated

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
