/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicLocal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gaussian area and exact cell primitives

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}

/-- Squared norm of a central Gaussian with value one at zero. -/
def areaAt (γ : ℝ) := √(Real.pi/γ)

/-- Its primitive is normalized at zero. -/
def areaTo (γ z : ℝ) := ∫ y in (0:ℝ)..z, exp (-γ*y^2)

/-- Each Gaussian gives a strictly positive finite weight. -/
theorem area_pos (hg : 0 < γ) : 0 < areaAt γ :=
  sqrt_pos.mpr (div_pos Real.pi_pos hg)

/-- Density of the continuous probability approximation. -/
theorem bell_sq (γ z : ℝ) : bell γ z*bell γ z = exp (-γ*z^2) := by
  rw [bell,← exp_add]
  congr 1
  ring

/-- Derivative at every real endpoint. -/
theorem area_derivative (γ z : ℝ) : HasDerivAt (areaTo γ) (exp (-γ*z^2)) z := by
  have h : Continuous (fun y : ℝ => exp (-γ*y^2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Exact total area in the limit of expanding blocks. -/
theorem area_limit (hg : 0 < γ) :
    Tendsto (fun R : ℝ => areaTo γ R-areaTo γ (-R)) atTop (𝓝 (areaAt γ)) := by
  have hh := MeasureTheory.intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hg)
    (tendsto_neg_atTop_atBot (G := ℝ)) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  rw [integral_gaussian] at hh
  apply hh.congr'
  filter_upwards with R
  have h : Continuous (fun y : ℝ => exp (-γ*y^2)) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => area_derivative γ y) (h.intervalIntegrable _ _)

/-- Average density over a single expanding-grid cell. -/
def density (n : ℕ) (a γ : ℝ) (i : ℕ) :=
  (areaTo γ (zoom n a (i+1))-areaTo γ (zoom n a i))/widthAt n

/-- Continuity of cell averages as the mesh tends to zero. -/
theorem density_limit (hl : l ≤ atTop) (γ : ℝ)
    (hz : Tendsto (fun n => zoom n a (I n)) l (𝓝 z)) :
    Tendsto (fun n => density n a γ (I n)) l (𝓝 (exp (-γ*z^2))) := by
  have he : ∀ᶠ n in l, ∃ y : ℝ, y ∈ Set.Icc (zoom n a (I n)) (zoom n a (I n+1)) ∧
      exp (-γ*y^2) = density n a γ (I n) := by
    filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
    have h₁ := (zoom_strict hn a) (Nat.lt_succ_self (I n))
    obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope (areaTo γ) (fun z => exp (-γ*z^2)) h₁
      (fun _ _ => (area_derivative _ _).continuousAt.continuousWithinAt)
      (fun _ _ => area_derivative _ _)
    refine ⟨y,Set.Ioo_subset_Icc_self hy,?_⟩
    rw [density,zoom_step hn]
    rwa [zoom_step hn,add_sub_cancel_left] at h
  obtain ⟨Y,hY⟩ := ActionRate.select he
  have ht := hz.add (width_limit.mono_left hl)
  rw [add_zero] at ht
  have hu : Tendsto Y l (𝓝 z) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz ht (hY.mono fun _ h => h.1.1)
    filter_upwards [hY,(eventually_ge_atTop 1).filter_mono hl] with n hy hn
    rw [← zoom_step hn]
    exact hy.1.2
  exact ((hu.pow 2).const_mul (-γ)).rexp.congr' (hY.mono fun _ h => h.2)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
