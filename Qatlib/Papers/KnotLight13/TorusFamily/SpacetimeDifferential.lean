/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnotLight13.TorusFamily.RationalPowerMaxwell
public import Qatlib.Papers.KnotLight13.TorusFamily.RationalSmoothness
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The spacetime differential of the rational Bateman pair

[Kedia2013TyingKnots], equations (1) and (5),
[DOI](https://doi.org/10.1103/PhysRevLett.111.150404).
The coordinate derivative formulas determine the full real Fréchet
differentials of the two potentials. These differentials give the Bateman
equation directly on the spacetime functions. A smooth sphere-valued pair
with a non-null cross product shows that the unit-sphere identity alone is
insufficient, even with both time derivatives nonzero at the test point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.KnotLight13.TorusFamily

open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnotLight13.Bateman (bateman_null)
open Qatlib.Papers.KnottedLight08.HopfField (cross3 dot3)

/-- The rational potential α as a function on spacetime. -/
def alpha (p : Spacetime) : ℂ := rationalAlpha p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The rational potential β as a function on spacetime. -/
def beta (p : Spacetime) : ℂ := rationalBeta p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The spatial columns of a spacetime differential. -/
def spatialColumns (D : Spacetime →L[ℝ] ℂ) : Fin 3 → ℂ :=
  fun j => D (![ ((1, 0, 0, 0) : Spacetime), (0, 1, 0, 0), (0, 0, 1, 0) ] j)

/-- The time column of a spacetime differential. -/
def timeColumn (D : Spacetime →L[ℝ] ℂ) : ℂ := D (0, 0, 0, 1)

/-- The Bateman equation on the two real Fréchet differentials at a point. -/
def BatemanCompatibleAt (a b : Spacetime → ℂ) (p : Spacetime) : Prop :=
  let Da := fderiv ℝ a p
  let Db := fderiv ℝ b p
  DifferentiableAt ℝ a p ∧ DifferentiableAt ℝ b p ∧
    cross3 (spatialColumns Da) (spatialColumns Db) =
      fun j => Complex.I * (timeColumn Da * spatialColumns Db j -
        timeColumn Db * spatialColumns Da j)

private theorem fderiv_apply_of_sections {f : Spacetime → ℂ}
    {x y z t : ℝ} {fx fy fz ft : ℂ}
    (hf : DifferentiableAt ℝ f (x, y, z, t))
    (hx : HasDerivAt (fun s => f (s, y, z, t)) fx x)
    (hy : HasDerivAt (fun s => f (x, s, z, t)) fy y)
    (hz : HasDerivAt (fun s => f (x, y, s, t)) fz z)
    (ht : HasDerivAt (fun s => f (x, y, z, s)) ft t)
    (v : Spacetime) :
    fderiv ℝ f (x, y, z, t) v =
      (v.1 : ℂ) * fx + (v.2.1 : ℂ) * fy + (v.2.2.1 : ℂ) * fz + (v.2.2.2 : ℂ) * ft := by
  let D := fderiv ℝ f (x, y, z, t)
  have hd : HasFDerivAt f D (x, y, z, t) := hf.hasFDerivAt
  have dx : D (1, 0, 0, 0) = fx :=
    (hd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk
      ((hasDerivAt_const x y).prodMk
        ((hasDerivAt_const x z).prodMk (hasDerivAt_const x t))))).unique hx
  have dy : D (0, 1, 0, 0) = fy :=
    (hd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk
      ((hasDerivAt_id y).prodMk
        ((hasDerivAt_const y z).prodMk (hasDerivAt_const y t))))).unique hy
  have dz : D (0, 0, 1, 0) = fz :=
    (hd.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk
      ((hasDerivAt_const z y).prodMk
        ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))))).unique hz
  have dt : D (0, 0, 0, 1) = ft :=
    (hd.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk
      ((hasDerivAt_const t y).prodMk
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))))).unique ht
  have hv : v =
      v.1 • ((1, 0, 0, 0) : Spacetime) + v.2.1 • ((0, 1, 0, 0) : Spacetime) +
      v.2.2.1 • ((0, 0, 1, 0) : Spacetime) + v.2.2.2 • ((0, 0, 0, 1) : Spacetime) := by
    ext <;> simp
  change D v = _
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, dx, dy, dz, dt, Complex.real_smul]

/-- The differential of α in an arbitrary real spacetime direction. -/
theorem fderiv_alpha_apply (x y z t : ℝ) (v : Spacetime) :
    fderiv ℝ alpha (x, y, z, t) v =
      (v.1 : ℂ) * alphaGradient x y z t 0 + (v.2.1 : ℂ) * alphaGradient x y z t 1 +
      (v.2.2.1 : ℂ) * alphaGradient x y z t 2 + (v.2.2.2 : ℂ) * alphaTimePartial x y z t :=
  fderiv_apply_of_sections (contDiff_rationalAlpha.differentiable (by simp) _)
    (hasDerivAt_rationalAlpha_x x y z t) (hasDerivAt_rationalAlpha_y x y z t)
    (hasDerivAt_rationalAlpha_z x y z t) (hasDerivAt_rationalAlpha_t x y z t) v

/-- The differential of β in an arbitrary real spacetime direction. -/
theorem fderiv_beta_apply (x y z t : ℝ) (v : Spacetime) :
    fderiv ℝ beta (x, y, z, t) v =
      (v.1 : ℂ) * betaGradient x y z t 0 + (v.2.1 : ℂ) * betaGradient x y z t 1 +
      (v.2.2.1 : ℂ) * betaGradient x y z t 2 + (v.2.2.2 : ℂ) * betaTimePartial x y z t :=
  fderiv_apply_of_sections (contDiff_rationalBeta.differentiable (by simp) _)
    (hasDerivAt_rationalBeta_x x y z t) (hasDerivAt_rationalBeta_y x y z t)
    (hasDerivAt_rationalBeta_z x y z t) (hasDerivAt_rationalBeta_t x y z t) v

/-- The explicit scalars of equation (5) satisfy equation (1) on all real spacetime. -/
theorem rational_pair_bateman_compatible (p : Spacetime) : BatemanCompatibleAt alpha beta p := by
  obtain ⟨x, y, z, t⟩ := p
  have ha : spatialColumns (fderiv ℝ alpha (x, y, z, t)) = alphaGradient x y z t := by
    funext j
    fin_cases j <;> simp [spatialColumns, fderiv_alpha_apply]
  have hb : spatialColumns (fderiv ℝ beta (x, y, z, t)) = betaGradient x y z t := by
    funext j
    fin_cases j <;> simp [spatialColumns, fderiv_beta_apply]
  have hta : timeColumn (fderiv ℝ alpha (x, y, z, t)) = alphaTimePartial x y z t := by
    simp [timeColumn, fderiv_alpha_apply]
  have htb : timeColumn (fderiv ℝ beta (x, y, z, t)) = betaTimePartial x y z t := by
    simp [timeColumn, fderiv_beta_apply]
  refine ⟨contDiff_rationalAlpha.differentiable (by simp) _,
    contDiff_rationalBeta.differentiable (by simp) _, ?_⟩
  simpa only [ha, hb, hta, htb] using bateman_rational_pair x y z t

/-- A sphere-valued test potential with both a spatial and a temporal phase. -/
def sphereAlpha (p : Spacetime) : ℂ :=
  (Real.cos (p.1 + p.2.2.2) : ℂ) * Complex.exp (Complex.I * ((p.2.1 + p.2.2.2 : ℝ) : ℂ))

/-- The sine potential completing the test pair on the unit sphere. -/
def sphereBeta (p : Spacetime) : ℂ := (Real.sin (p.1 + p.2.2.2) : ℂ)

/-- Both potentials of the sphere-valued example are globally smooth. -/
theorem sphere_pair_smooth :
    ContDiff ℝ ⊤ sphereAlpha ∧ ContDiff ℝ ⊤ sphereBeta := by
  constructor
  · unfold sphereAlpha
    exact (contDiff_complex_ofReal_fun (by fun_prop)).mul
      ((contDiff_const.mul (contDiff_complex_ofReal_fun (by fun_prop))).cexp)
  · unfold sphereBeta
    exact contDiff_complex_ofReal_fun (by fun_prop)

/-- The test pair takes values on the unit sphere for all real spacetime. -/
theorem sphere_pair_unit (p : Spacetime) :
    Complex.normSq (sphereAlpha p) + Complex.normSq (sphereBeta p) = 1 := by
  unfold sphereAlpha sphereBeta
  rw [Complex.normSq_mul]
  have hphase : Complex.normSq
      (Complex.exp (Complex.I * ((p.2.1 + p.2.2.2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp]
    simp [Complex.mul_re]
  simpa only [hphase, mul_one, Complex.normSq_ofReal, pow_two] using
    Real.cos_sq_add_sin_sq (p.1 + p.2.2.2)

private theorem sphere_alpha_differential (v : Spacetime) :
    fderiv ℝ sphereAlpha 0 v = (v.2.1 + v.2.2.2 : ℝ) • Complex.I := by
  have hd : DifferentiableAt ℝ sphereAlpha (0 : Spacetime) :=
    sphere_pair_smooth.1.differentiable (by simp) _
  have hcos : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hphase : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) Complex.I 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).cexp)
  have hx : HasDerivAt (fun s => sphereAlpha (s, 0, 0, 0)) 0 0 := by
    simpa [sphereAlpha] using hcos
  have hy : HasDerivAt (fun s => sphereAlpha (0, s, 0, 0)) Complex.I 0 := by
    simpa [sphereAlpha] using hphase
  have hz : HasDerivAt (fun s => sphereAlpha (0, 0, s, 0)) 0 0 :=
    hasDerivAt_const 0 (sphereAlpha (0, 0, 0, 0))
  have ht : HasDerivAt (fun s => sphereAlpha (0, 0, 0, s)) Complex.I 0 := by
    simpa [sphereAlpha] using hcos.fun_mul hphase
  rw [show (0 : Spacetime) = (0, 0, 0, 0) from rfl,
    fderiv_apply_of_sections hd hx hy hz ht]
  simp [Complex.real_smul, add_mul]

private theorem sphere_beta_differential (v : Spacetime) :
    fderiv ℝ sphereBeta 0 v = ((v.1 + v.2.2.2 : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ sphereBeta (0 : Spacetime) :=
    sphere_pair_smooth.2.differentiable (by simp) _
  have hsin : HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hx : HasDerivAt (fun s => sphereBeta (s, 0, 0, 0)) 1 0 := by
    simpa [sphereBeta] using hsin
  have hy : HasDerivAt (fun s => sphereBeta (0, s, 0, 0)) 0 0 :=
    hasDerivAt_const 0 (sphereBeta (0, 0, 0, 0))
  have hz : HasDerivAt (fun s => sphereBeta (0, 0, s, 0)) 0 0 :=
    hasDerivAt_const 0 (sphereBeta (0, 0, 0, 0))
  have ht : HasDerivAt (fun s => sphereBeta (0, 0, 0, s)) 1 0 := by
    simpa [sphereBeta] using hsin
  rw [show (0 : Spacetime) = (0, 0, 0, 0) from rfl,
    fderiv_apply_of_sections hd hx hy hz ht]
  simp

/-- Both time columns of the sphere-valued counterexample are nonzero at the origin. -/
theorem sphere_pair_time_columns :
    timeColumn (fderiv ℝ sphereAlpha 0) = Complex.I ∧
      timeColumn (fderiv ℝ sphereBeta 0) = 1 := by
  simp [timeColumn, sphere_alpha_differential, sphere_beta_differential]

/-- The spatial gradient cross product of the test pair is non-null at the origin. -/
theorem sphere_pair_cross_square :
    let F := cross3 (spatialColumns (fderiv ℝ sphereAlpha 0))
      (spatialColumns (fderiv ℝ sphereBeta 0))
    dot3 F F = -1 := by
  simp [dot3, cross3, spatialColumns, sphere_alpha_differential, sphere_beta_differential,
    Complex.I_mul_I]

/-- The sphere-valued counterexample fails Bateman compatibility at the origin. -/
theorem sphere_pair_not_bateman_compatible : ¬ BatemanCompatibleAt sphereAlpha sphereBeta 0 := by
  intro h
  have hn := bateman_null _ _ _ _ h.2.2
  rw [sphere_pair_cross_square] at hn
  exact neg_ne_zero.mpr one_ne_zero hn

end Qatlib.Papers.KnotLight13.TorusFamily
