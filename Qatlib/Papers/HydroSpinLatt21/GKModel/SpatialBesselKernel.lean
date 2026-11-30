/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HydroSpinLatt21.GKModel.BesselProfile
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spatial Bessel kernel and its signed pair reduction

[Saenz2021HydroSpinLattices], Methods, use the zeroth Bessel profile
for the wave field and its first and second derivatives for the signed
pair potential in Eqs. (24)–(26). The spatial kernel is symmetric in
the source and receiver coordinates. A bound on the actual second
derivative of the Bessel profile controls truncation at the nominal
separation, uniformly over pairs in the specified radial interval.

See [the published article](https://doi.org/10.1038/s41586-021-03682-1).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HydroSpinLatt21.GKModel

open Set
open Qatlib.Papers.HydroSpinLatt21.GKModel

/-- A radial source-to-receiver wave kernel in the physical Euclidean plane. -/
def spatialBesselKernel (F k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  F * besselJ0Profile (k * dist x y)

/-- Swapping source and receiver preserves their Bessel wave kernel. -/
theorem spatial_bessel_kernel_exchange (F k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    spatialBesselKernel F k x y = spatialBesselKernel F k y x := by
  simp only [spatialBesselKernel, dist_comm x y]

/-- First-order Taylor truncation of the true zeroth Bessel profile.
A curvature bound on the closed segment gives a quadratic error. -/
theorem bessel_profile_linear_error {a b C : ℝ} (hC : 0 ≤ C)
    (hcurv : ∀ x ∈ uIcc a b, |besselJ0Curv x| ≤ C) :
    |besselJ0Profile b - (besselJ0Profile a + (b - a) * besselJ0Slope a)| ≤
      C * |b - a| ^ 2 := by
  let residual (x : ℝ) := besselJ0Profile x - (besselJ0Profile a + (x - a) * besselJ0Slope a)
  have hd (x : ℝ) :
      HasDerivAt residual (besselJ0Slope x - besselJ0Slope a) x := by
    have hp := ((hasDerivAt_id x).sub_const a).mul_const (besselJ0Slope a)
    have hj := hasDerivAt_besselJ0Profile x
    rw [← besselJ0Slope_eq] at hj
    have h := hj.fun_sub (hp.const_add (besselJ0Profile a))
    simpa only [residual, id_eq, one_mul] using h
  have hlocal (x : ℝ) (hx : x ∈ uIcc a b) : |x - a| ≤ |b - a| := by
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hab)]
      exact sub_le_sub_right hx.2 a
    · rw [uIcc_comm, uIcc_of_le hba] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith [hx.1]
  have hgrad (x : ℝ) (hx : x ∈ uIcc a b) :
      |besselJ0Slope x - besselJ0Slope a| ≤ C * |b - a| := by
    have h := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
      (f := besselJ0Slope)
      (fun t _ => (hasDerivAt_besselJ0Slope t).differentiableAt)
      (fun t ht => by simpa only [besselJ0Curv, Real.norm_eq_abs] using hcurv t ht)
      (left_mem_uIcc : a ∈ uIcc a b) hx
    exact (by simpa only [Real.norm_eq_abs] using h :
      |besselJ0Slope x - besselJ0Slope a| ≤ C * |x - a|).trans
      (mul_le_mul_of_nonneg_left (hlocal x hx) hC)
  have hb := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
    (f := residual) (fun x _ => (hd x).differentiableAt)
    (fun x hx => by rw [(hd x).deriv, Real.norm_eq_abs]; exact hgrad x hx)
    (left_mem_uIcc : a ∈ uIcc a b) (right_mem_uIcc : b ∈ uIcc a b)
  have ha : residual a = 0 := by simp [residual]
  rw [ha, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two] at hb
  exact hb

/-- Centering at a nominal separation `L` gives the spatial wave kernel
an explicit first-order truncation bound in the separation error. -/
theorem spatial_bessel_kernel_linear_error (F k L C : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (hC : 0 ≤ C)
    (hcurv : ∀ z ∈ uIcc (k * L) (k * dist x y), |besselJ0Curv z| ≤ C) :
    |spatialBesselKernel F k x y -
      F * (besselJ0Profile (k * L) + (k * (dist x y - L)) * besselJ0Slope (k * L))| ≤
      |F| * (C * |k * (dist x y - L)| ^ 2) := by
  rw [spatialBesselKernel, ← mul_sub, abs_mul, mul_sub]
  exact mul_le_mul_of_nonneg_left (bessel_profile_linear_error hC hcurv) (abs_nonneg _)

/-- The longitudinal coefficient of Eq. (25) uses the actual second
derivative of the signed Bessel profile. -/
def besselLongitudinal (F k r L : ℝ) : ℝ := F * k * r * besselJ0Curv (k * L)

/-- The transverse coefficient of Eq. (26) uses the signed first derivative. -/
def besselTransverse (F k r L : ℝ) : ℝ := F * r / L * besselJ0Slope (k * L)

/-- The exact signed pair potential of Eq. (24) with the Bessel coefficients. -/
def besselSignedPairPotential (F k r L φ ψ : ℝ) : ℝ :=
  gkPairPotential (besselLongitudinal F k r L) (besselTransverse F k r L) φ ψ

/-- The nominal Bessel interaction keeps the signed half weights of both
squared phase gaps in Eq. (24). -/
theorem bessel_signed_pair_potential_eq (F k r L φ ψ : ℝ) :
    besselSignedPairPotential F k r L φ ψ =
      (besselLongitudinal F k r L / 2) * (Real.cos φ - Real.cos ψ) ^ 2 +
        (besselTransverse F k r L / 2) * (Real.sin φ - Real.sin ψ) ^ 2 := by
  rw [besselSignedPairPotential, gkPairPotential_eq, cosGapSq, sinGapSq]

/-- The signed phase potential preserves exchange symmetry for all
longitudinal and transverse coefficient signs. -/
theorem bessel_signed_pair_potential_exchange (F k r L φ ψ : ℝ) :
    besselSignedPairPotential F k r L φ ψ = besselSignedPairPotential F k r L ψ φ :=
  gk_pair_potential_exchange (besselLongitudinal F k r L) (besselTransverse F k r L) φ ψ

/-- The receiving phase derivative is the negative of the signed pair force. -/
theorem bessel_signed_pair_potential_hasDerivAt (F k r L φ ψ : ℝ) :
    HasDerivAt (fun x => besselSignedPairPotential F k r L x ψ)
      (-(gkPairForce (besselLongitudinal F k r L) (besselTransverse F k r L) φ ψ)) φ :=
  gk_pair_potential_has_deriv_at (besselLongitudinal F k r L) (besselTransverse F k r L) φ ψ

end Qatlib.Papers.HydroSpinLatt21.GKModel
