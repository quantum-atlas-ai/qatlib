/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform mean-value estimates for the integrated phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {f g : ℝ → ℝ} {L : ℝ}

private theorem increment_forwards (hf : ∀ z ∈ band c, HasDerivAt f (g z) z)
    (hu : u ∈ band c) (hv : v ∈ band c) (h : u < v) :
    ∃ z ∈ band c, f v-f u = g z*(v-u) ∧ |z-u| ≤ |v-u| ∧ |z-v| ≤ |v-u| := by
  have hI : Set.Icc u v ⊆ band c := fun _ hz => ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun _ hx => (hf _ (hI hx)).continuousAt.continuousWithinAt)
    (fun _ hx => hf _ (hI (Set.Ioo_subset_Icc_self hx)))
  refine ⟨z,hI (Set.Ioo_subset_Icc_self hz),((eq_div_iff (sub_pos.mpr h).ne').mp he).symm,?_⟩
  rw [abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr hz.1),abs_of_neg (sub_neg.mpr hz.2)]
  constructor <;> linarith only [hz.1,hz.2]

/-- Mean-value point in the band for either orientation, also bounding
its distance to both ends of the step. -/
theorem mean_point (hf : ∀ z ∈ band c, HasDerivAt f (g z) z)
    (hu : u ∈ band c) (hv : v ∈ band c) :
    ∃ z ∈ band c, f v-f u = g z*(v-u) ∧ |z-u| ≤ |v-u| ∧ |z-v| ≤ |v-u| := by
  rcases lt_trichotomy u v with h|h|h
  · exact increment_forwards hf hu hv h
  · subst v
    exact ⟨u,hu,by simp⟩
  obtain ⟨z,hz,he,ha,hb⟩ := increment_forwards hf hv hu h
  rw [abs_sub_comm v u]
  exact ⟨z,hz,by linarith only [he],hb,ha⟩

/-- A bound on the integrated phase between any two weights. -/
theorem Regularity.integral (hr : Regularity q t a b c L) (ht : t < 1)
    (hc : 0 < c) (hu : u ∈ band c) (hv : v ∈ band c) :
    |primitive q t v-primitive q t u| ≤ L*|v-u| := by
  obtain ⟨z,hz,he,_⟩ := mean_point (fun _ h => primitive_deriv q ht (interior hc h)) hu hv
  rw [he,abs_mul,abs_of_nonneg (momentum_nonneg q ht (interior hc hz))]
  exact mul_le_mul_of_nonneg_right (hr.2.1 z hz) (abs_nonneg _)

/-- From a zero of the phase the primitive has a quadratic error. -/
theorem Regularity.quadratic (hr : Regularity q t a b c L) (ht : t < 1)
    (hc : 0 < c) (hu : u ∈ band c) (hv : v ∈ band c) (hb : Best q t u) :
    |primitive q t v-primitive q t u| ≤ L*|v-u|^2 := by
  obtain ⟨z,hz,he,hd,_⟩ := mean_point (fun _ h => primitive_deriv q ht (interior hc h)) hu hv
  have hh := (hr.from_zero hz hu hb).trans (mul_le_mul_of_nonneg_left hd hr.pos.le)
  rw [he,abs_mul,abs_of_nonneg (momentum_nonneg q ht (interior hc hz)),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
