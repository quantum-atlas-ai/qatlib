/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Qatlib.Papers.Schrodinger25.MainResults.Truncation.PeriodicModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary flux of diagonal transport

[JinEtAl2025Schrodinger], Lemmas 5.2 and 5.4, equations (5.3), (5.4) and (5.9),
in [arXiv:2505.00370v4](https://arxiv.org/abs/2505.00370v4).
Each velocity transports one squared amplitude along an affine characteristic.
The signed time integral becomes the oriented spatial integral over its path.
For periodic transport at the left endpoint, positive velocities enter from the
right and negative velocities enter from the left. The travel bounds allow at
most one traversal of the period. The estimates apply to the diagonal
characteristic model with explicit square-integrability on the relevant tails.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace Qatlib.Papers.Schrodinger25.MainResults.Truncation

open Qatlib.Papers.Schrodinger25.MainResults
open Qatlib.Papers.Schrodinger25.MainResults.Truncation

variable {ι : Type*} [Fintype ι]

/-- The velocity-weighted sum of the squared amplitudes of the nonperiodic solution. -/
def fluxTrace (ψ : ℝ → ℂ) (lam : ι → ℝ) (u : ι → ℂ) (t p : ℝ) : ℝ :=
  ∑ j, lam j * ‖charSolution ψ lam u t p j‖ ^ 2

/-- The integral of the squared initial vector norm over a spatial set. -/
def initialMass (ψ : ℝ → ℂ) (u : ι → ℂ) (s : Set ℝ) : ℝ :=
  ∫ p in s, vecNormSq (fun j => ψ p * u j)

/-- Square-integrability of a profile is preserved by scaling a coordinate. -/
private theorem component_integrable {ψ : ℝ → ℂ} {s : Set ℝ}
    (h : IntegrableOn (fun p => ‖ψ p‖ ^ 2) s) (a : ℂ) :
    IntegrableOn (fun p => ‖ψ p * a‖ ^ 2) s := by
  simpa only [IntegrableOn, norm_mul, mul_pow] using h.mul_const (‖a‖ ^ 2)

/-- Initial mass decomposes over the characteristic coordinates. -/
private theorem initialMass_eq_sum (ψ : ℝ → ℂ) (u : ι → ℂ) {s : Set ℝ}
    (h : IntegrableOn (fun p => ‖ψ p‖ ^ 2) s) :
    initialMass ψ u s = ∑ j, ∫ p in s, ‖ψ p * u j‖ ^ 2 := by
  unfold initialMass vecNormSq
  apply integral_finsetSum
  intro j _
  exact component_integrable h (u j)

/-- A weighted characteristic has integrable flux and is bounded by the mass of any
spatial set containing its path. -/
private theorem characteristic_bound {f : ℝ → ℝ} {s : Set ℝ} {c μ T : ℝ}
    (hf : IntegrableOn f s) (hn : ∀ x, 0 ≤ f x)
    (hs : uIoc (c - μ * T) c ⊆ s) :
    IntervalIntegrable (fun t => μ * f (c - μ * t)) volume 0 T ∧
      |∫ t in (0 : ℝ)..T, μ * f (c - μ * t)| ≤ ∫ x in s, f x := by
  have hi := intervalIntegrable_iff.mpr (hf.mono_set hs)
  constructor
  · by_cases hμ : μ = 0
    · simp [hμ]
    · have h := (hi.comp_sub_left c).comp_mul_left (c := μ)
      have hT' : (c - (c - μ * T)) / μ = T := by
        field_simp [hμ]
        ring
      simpa only [hT', sub_self, zero_div] using h.symm.const_mul μ
  · rw [intervalIntegral.integral_const_mul]
    have heq := intervalIntegral.smul_integral_comp_sub_mul
      (a := (0 : ℝ)) (b := T) f μ c
    simp only [smul_eq_mul, mul_zero, sub_zero] at heq
    rw [heq, intervalIntegral.abs_integral_eq_abs_integral_uIoc,
      abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc (fun x _ => hn x))]
    exact setIntegral_mono_set hf (Filter.Eventually.of_forall hn) hs.eventuallySubset

/-- The absolute integrated sum of characteristic fluxes is bounded by the sum of
their individual bounds. -/
private theorem integrated_sum_le {g : ι → ℝ → ℝ} {b : ι → ℝ} {T : ℝ}
    (h : ∀ j, IntervalIntegrable (g j) volume 0 T ∧
      |∫ t in (0 : ℝ)..T, g j t| ≤ b j) :
    |∫ t in (0 : ℝ)..T, ∑ j, g j t| ≤ ∑ j, b j := by
  rw [intervalIntegral.integral_finsetSum (fun j _ => (h j).1)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => (h j).2))

/-- The nonperiodic boundary flux is bounded by the initial mass of a set containing
all the characteristic paths from the observation point. -/
private theorem boundary_flux_le (ψ : ℝ → ℂ) (lam : ι → ℝ) (u : ι → ℂ)
    {c T : ℝ} {s : Set ℝ} (h : IntegrableOn (fun p => ‖ψ p‖ ^ 2) s)
    (hs : ∀ j, uIoc (c - lam j * T) c ⊆ s) :
    |∫ t in (0 : ℝ)..T, fluxTrace ψ lam u t c| ≤ initialMass ψ u s := by
  rw [initialMass_eq_sum ψ u h]
  unfold fluxTrace charSolution
  exact integrated_sum_le
    (g := fun j t => lam j * ‖ψ (c - lam j * t) * u j‖ ^ 2)
    (b := fun j => ∫ p in s, ‖ψ p * u j‖ ^ 2) fun j =>
      characteristic_bound (component_integrable h (u j)) (fun _ => sq_nonneg _) (hs j)

/-- At the left boundary, the absolute flux is bounded by the initial mass up to
the furthest rightward footpoint. This is (5.3) of [JinEtAl2025Schrodinger], Lemma 5.2. -/
theorem left_boundary_flux_le_initial_mass (ψ : ℝ → ℂ) (lam : ι → ℝ) (u : ι → ℂ)
    (L lamNeg T : ℝ) (hT : 0 ≤ T) (hNeg : 0 ≤ lamNeg)
    (hLam : ∀ j, -lamNeg ≤ lam j)
    (h : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Iic (-L + lamNeg * T))) :
    |∫ t in (0 : ℝ)..T, fluxTrace ψ lam u t (-L)| ≤
      initialMass ψ u (Iic (-L + lamNeg * T)) := by
  apply boundary_flux_le ψ lam u h
  intro j x hx
  have h1 := mul_le_mul_of_nonneg_right (hLam j) hT
  have h2 := mul_nonneg hNeg hT
  exact hx.2.trans (max_le (by linarith [neg_mul lamNeg T]) (by linarith))

/-- At the right boundary, the absolute flux is bounded by the initial mass from
the furthest leftward footpoint. This is (5.4) of [JinEtAl2025Schrodinger], Lemma 5.2. -/
theorem right_boundary_flux_le_initial_mass (ψ : ℝ → ℂ) (lam : ι → ℝ) (u : ι → ℂ)
    (R lamPos T : ℝ) (hT : 0 ≤ T) (hPos : 0 ≤ lamPos)
    (hLam : ∀ j, lam j ≤ lamPos)
    (h : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Ici (R - lamPos * T))) :
    |∫ t in (0 : ℝ)..T, fluxTrace ψ lam u t R| ≤
      initialMass ψ u (Ici (R - lamPos * T)) := by
  apply boundary_flux_le ψ lam u h
  intro j x hx
  have h1 := mul_le_mul_of_nonneg_right (hLam j) hT
  have h2 := mul_nonneg hPos hT
  exact (le_min (by linarith) (by linarith)).trans hx.1.le

/-- The two nonperiodic boundary flux estimates in [JinEtAl2025Schrodinger], Lemma 5.2. -/
theorem boundary_flux_le_initial_mass (ψ : ℝ → ℂ) (lam : ι → ℝ) (u : ι → ℂ)
    (L R lamPos lamNeg T : ℝ) (hT : 0 ≤ T) (hPos : 0 ≤ lamPos) (hNeg : 0 ≤ lamNeg)
    (hl : ∀ j, -lamNeg ≤ lam j) (hr : ∀ j, lam j ≤ lamPos)
    (hL : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Iic (-L + lamNeg * T)))
    (hR : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Ici (R - lamPos * T))) :
    |∫ t in (0 : ℝ)..T, fluxTrace ψ lam u t (-L)| ≤
      initialMass ψ u (Iic (-L + lamNeg * T)) ∧
    |∫ t in (0 : ℝ)..T, fluxTrace ψ lam u t R| ≤
      initialMass ψ u (Ici (R - lamPos * T)) :=
  ⟨left_boundary_flux_le_initial_mass ψ lam u L lamNeg T hT hNeg hl hL,
    right_boundary_flux_le_initial_mass ψ lam u R lamPos T hT hPos hr hR⟩

/-- Folding fixes a point in the half-open fundamental interval. -/
private theorem periodize_of_mem {L R p : ℝ} (h : 0 < R + L)
    (hp : p ∈ Ico (-L) R) : periodize L R p = p := by
  have hz : 0 ≤ (p + L) / (R + L) := div_nonneg (by linarith [hp.1]) h.le
  have ho : (p + L) / (R + L) < 1 := (div_lt_iff₀ h).2 (by linarith [hp.2])
  unfold periodize
  rw [Int.fract_eq_self.mpr ⟨hz, ho⟩, div_mul_cancel₀ _ h.ne']
  ring

/-- Translating a footpoint by one period preserves its folded position. -/
private theorem periodize_add_period {L R p : ℝ} (h : 0 < R + L) :
    periodize L R (p + (R + L)) = periodize L R p := by
  unfold periodize
  rw [show (p + (R + L) + L) / (R + L) = (p + L) / (R + L) + 1 by
    field_simp [h.ne']
    ring, Int.fract_add_one]

/-- At the left endpoint, over at most one traversal, the periodic flux is bounded
by the sum of the two initial strip masses. This is the diagonal characteristic
case of (5.9) of [JinEtAl2025Schrodinger], Lemma 5.4. -/
theorem periodic_boundary_flux_le_initial_mass (ψ : ℝ → ℂ) (lam : ι → ℝ) (u : ι → ℂ)
    (L R lamPos lamNeg T : ℝ) (hT : 0 ≤ T) (hPeriod : 0 < R + L)
    (hl : ∀ j, -lamNeg ≤ lam j) (hr : ∀ j, lam j ≤ lamPos)
    (hTravelL : lamNeg * T ≤ R + L) (hTravelR : lamPos * T ≤ R + L)
    (hL : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Icc (-L) (-L + lamNeg * T)))
    (hR : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Icc (R - lamPos * T) R)) :
    |∫ t in (0 : ℝ)..T, fluxTraceW ψ lam u L R t (-L)| ≤
      initialMass ψ u (Icc (-L) (-L + lamNeg * T)) +
        initialMass ψ u (Icc (R - lamPos * T) R) := by
  rw [initialMass_eq_sum ψ u hL, initialMass_eq_sum ψ u hR, ← Finset.sum_add_distrib]
  apply integrated_sum_le (g := fun j t => lam j * ‖periodicSolutionW ψ lam u L R t (-L) j‖ ^ 2)
  intro j
  let f : ℝ → ℝ := fun p => ‖ψ p * u j‖ ^ 2
  have hfL : IntegrableOn f (Icc (-L) (-L + lamNeg * T)) := component_integrable hL (u j)
  have hfR : IntegrableOn f (Icc (R - lamPos * T) R) := component_integrable hR (u j)
  have hn : ∀ p, 0 ≤ f p := fun _ => sq_nonneg _
  have hmL : 0 ≤ ∫ p in Icc (-L) (-L + lamNeg * T), f p :=
    setIntegral_nonneg measurableSet_Icc (fun p _ => hn p)
  have hmR : 0 ≤ ∫ p in Icc (R - lamPos * T) R, f p :=
    setIntegral_nonneg measurableSet_Icc (fun p _ => hn p)
  change IntervalIntegrable (fun t => lam j * f (periodize L R (-L - lam j * t))) volume 0 T ∧
    |∫ t in (0 : ℝ)..T, lam j * f (periodize L R (-L - lam j * t))| ≤
      (∫ p in Icc (-L) (-L + lamNeg * T), f p) + (∫ p in Icc (R - lamPos * T) R, f p)
  have compare {c : ℝ}
      (he : ∀ t ∈ Ioo (0 : ℝ) T, periodize L R (-L - lam j * t) = c - lam j * t) :
      (fun t => lam j * f (c - lam j * t)) =ᵐ[volume.restrict (uIoc 0 T)]
        (fun t => lam j * f (periodize L R (-L - lam j * t))) := by
    rw [uIoc_of_le hT, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [he t ht]
  by_cases hs : 0 < lam j
  · have hb := mul_le_mul_of_nonneg_right (hr j) hT
    have h0 := mul_nonneg hs.le hT
    have hsub : uIoc (R - lam j * T) R ⊆ Icc (R - lamPos * T) R := by
      rw [uIoc_of_le (by linarith)]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl)
    have hbnd := characteristic_bound hfR hn hsub
    have he := compare (c := R) (by
      intro t ht
      have ha := mul_pos hs ht.1
      have hd := mul_lt_mul_of_pos_left ht.2 hs
      rw [← periodize_add_period hPeriod,
        show -L - lam j * t + (R + L) = R - lam j * t by ring]
      exact periodize_of_mem hPeriod ⟨by linarith, by linarith⟩)
    refine ⟨hbnd.1.congr_ae he, ?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict he]
    exact hbnd.2.trans (le_add_of_nonneg_left hmL)
  · have hs' : lam j ≤ 0 := le_of_not_gt hs
    have hb := mul_le_mul_of_nonneg_right (hl j) hT
    rw [neg_mul] at hb
    have h0 := mul_nonpos_of_nonpos_of_nonneg hs' hT
    have hsub : uIoc (-L - lam j * T) (-L) ⊆ Icc (-L) (-L + lamNeg * T) := by
      rw [uIoc_of_ge (by linarith)]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith))
    have hbnd := characteristic_bound hfL hn hsub
    have he := compare (c := -L) (by
      intro t ht
      have ha := mul_nonpos_of_nonpos_of_nonneg hs' ht.1.le
      apply periodize_of_mem hPeriod
      refine ⟨by linarith, ?_⟩
      rcases hs'.lt_or_eq with hn' | hz
      · have hd := mul_lt_mul_of_neg_left ht.2 hn'
        linarith
      · simpa [hz] using (show -L < R by linarith))
    refine ⟨hbnd.1.congr_ae he, ?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict he]
    exact hbnd.2.trans (le_add_of_nonneg_right hmR)

end Qatlib.Papers.Schrodinger25.MainResults.Truncation
