/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.HopfField.RanadaDecay
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Cartesian decay of the transported Rañada potential

The spatial differential of the printed rational ray map approaches
the identity in operator norm. Its inverse has a uniform exterior
bound. The transported gauge therefore decays in all Cartesian
directions, on every fixed-time slice.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bornology Filter
open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnottedLight08.HopfField
open Qatlib.Papers.KnottedLight08.NullLinking
open scoped Topology

namespace Qatlib.Papers.KnottedLight08.HopfField

private abbrev Point := ℝ × ℝ × ℝ

private def rayScale (p : Point) : ℝ := hopfScale p.1 p.2.1 p.2.2

private def rayNumerator (p : Point) : Fin 3 → ℝ :=
  ![p.2.1 - p.2.2 * p.1, -(p.1 + p.2.2 * p.2.1), -(p.2.2 ^ 2 + 1)]

private def rayNumeratorSlope (p u : Point) : Fin 3 → ℝ :=
  ![u.2.1 - (p.2.2 * u.1 + p.1 * u.2.2),
    -(u.1 + (p.2.2 * u.2.1 + p.2.1 * u.2.2)), -(2 * p.2.2 * u.2.2)]

private def rayScaleSlope (p u : Point) : ℝ :=
  2 * p.1 * u.1 + 2 * p.2.1 * u.2.1 + 2 * p.2.2 * u.2.2

private def rayQuotientSlope (p u : Point) (i : Fin 3) : ℝ :=
  (rayNumeratorSlope p u i * rayScale p - rayNumerator p i * rayScaleSlope p u) / rayScale p ^ 2

private theorem spatial_norm_bounds (p : Point) :
    |p.1| ≤ ‖p‖ ∧ |p.2.1| ≤ ‖p‖ ∧ |p.2.2| ≤ ‖p‖ := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem spatial_norm_le_scale_sqrt (p : Point) :
    ‖p‖ ≤ Real.sqrt (rayScale p) := by
  have hp (x : ℝ) (hx : x ^ 2 ≤ rayScale p) : |x| ≤ Real.sqrt (rayScale p) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hx
  simp only [Prod.norm_def, Real.norm_eq_abs]
  refine max_le (hp _ ?_) (max_le (hp _ ?_) (hp _ ?_))
  all_goals dsimp only [rayScale, hopfScale]
  all_goals nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

private theorem ray_quotient_slope_bound (p u : Point) (i : Fin 3) :
    |rayQuotientSlope p u i| ≤ 15 * ‖u‖ / Real.sqrt (rayScale p) := by
  let d := rayScale p
  let R := Real.sqrt d
  let U := ‖u‖
  have hd : 0 < d := hopf_scale_pos p.1 p.2.1 p.2.2
  have hR : 0 < R := Real.sqrt_pos.mpr hd
  have hRd : R ^ 2 = d := Real.sq_sqrt hd.le
  have hR1 : 1 ≤ R := by
    change 1 ≤ Real.sqrt d
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    dsimp only [d, rayScale, hopfScale]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hU : 0 ≤ U := norm_nonneg _
  rcases spatial_norm_bounds p with ⟨hxp, hyp, hzp⟩
  rcases spatial_norm_bounds u with ⟨hu₁, hu₂, hu₃⟩
  have hx := hxp.trans (spatial_norm_le_scale_sqrt p)
  have hy := hyp.trans (spatial_norm_le_scale_sqrt p)
  have hz := hzp.trans (spatial_norm_le_scale_sqrt p)
  have hp' (x y : ℝ) (hx' : |x| ≤ R) (hy' : |y| ≤ U) : |x * y| ≤ R * U := by
    rw [abs_mul]
    exact mul_le_mul hx' hy' (abs_nonneg _) hR.le
  have hpp (x y : ℝ) (hx' : |x| ≤ R) (hy' : |y| ≤ R) : |x * y| ≤ d := by
    rw [abs_mul, ← hRd, pow_two]
    exact mul_le_mul hx' hy' (abs_nonneg _) hR.le
  have hN : |rayNumerator p i| ≤ 2 * d := by
    fin_cases i
    · change |p.2.1 - p.2.2 * p.1| ≤ 2 * d
      refine (abs_sub _ _).trans ?_
      nlinarith [hy, hpp p.2.2 p.1 hz hx]
    · change |-(p.1 + p.2.2 * p.2.1)| ≤ 2 * d
      rw [abs_neg]
      refine (abs_add_le _ _).trans ?_
      nlinarith [hx, hpp p.2.2 p.2.1 hz hy]
    · change |-(p.2.2 ^ 2 + 1)| ≤ 2 * d
      rw [abs_neg, abs_of_nonneg (by positivity)]
      dsimp only [d, rayScale, hopfScale]
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hv : U ≤ R * U := by nlinarith [mul_nonneg (sub_nonneg.mpr hR1) hU]
  have hN' : |rayNumeratorSlope p u i| ≤ 3 * R * U := by
    fin_cases i
    · change |u.2.1 - (p.2.2 * u.1 + p.1 * u.2.2)| ≤ _
      refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      linarith [hu₂.trans hv, hp' p.2.2 u.1 hz hu₁, hp' p.1 u.2.2 hx hu₃]
    · change |-(u.1 + (p.2.2 * u.2.1 + p.2.1 * u.2.2))| ≤ _
      rw [abs_neg]
      refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      linarith [hu₁.trans hv, hp' p.2.2 u.2.1 hz hu₂, hp' p.2.1 u.2.2 hy hu₃]
    · change |-(2 * p.2.2 * u.2.2)| ≤ _
      rw [abs_neg, mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hp' p.2.2 u.2.2 hz hu₃, mul_nonneg hR.le hU]
  have hD' : |rayScaleSlope p u| ≤ 6 * R * U := by
    unfold rayScaleSlope
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h₁ := hp' p.1 u.1 hx hu₁
    have h₂ := hp' p.2.1 u.2.1 hy hu₂
    have h₃ := hp' p.2.2 u.2.2 hz hu₃
    simp only [abs_mul] at h₁ h₂ h₃
    linarith
  unfold rayQuotientSlope
  change |(rayNumeratorSlope p u i * d - rayNumerator p i * rayScaleSlope p u) / d ^ 2| ≤
    15 * U / R
  rw [abs_div, abs_of_pos (pow_pos hd _)]
  apply (div_le_iff₀ (pow_pos hd _)).mpr
  calc
    _ ≤ |rayNumeratorSlope p u i * d| + |rayNumerator p i * rayScaleSlope p u| :=
      abs_sub _ _
    _ ≤ 3 * R * U * d + 2 * d * (6 * R * U) := by
      rw [abs_mul, abs_of_pos hd, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hN' hd.le)
        (mul_le_mul hN hD' (abs_nonneg _) (by positivity))
    _ = (15 * U / R) * d ^ 2 := by
      rw [← hRd]
      field_simp
      ring

private theorem ray_differential_components (t : ℝ) (p u : Point) (i : Fin 3) :
    cartesianCoordinates (fderiv ℝ (batemanRay t) p u - u) i =
      2 * t * rayQuotientSlope p u i := by
  let line (s : ℝ) : Point := p + s • u
  have hzero : line 0 = p := by simp [line]
  have hline : HasDerivAt line u 0 := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have hX : HasDerivAt (fun s => (line s).1) u.1 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add p.1
  have hY : HasDerivAt (fun s => (line s).2.1) u.2.1 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.1).const_add p.2.1
  have hZ : HasDerivAt (fun s => (line s).2.2) u.2.2 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.2).const_add p.2.2
  have hD : HasDerivAt (fun s => rayScale (line s)) (rayScaleSlope p u) 0 := by
    convert ((((hX.pow 2).add (hY.pow 2)).add (hZ.pow 2)).add_const 1) using 1
    · rfl
    · simp [rayScaleSlope, hzero]
  have hN (j : Fin 3) : HasDerivAt (fun s => rayNumerator (line s) j) (rayNumeratorSlope p u j) 0 := by
    fin_cases j
    · convert hY.sub (hZ.mul hX) using 1
      · rfl
      · simp [rayNumeratorSlope, hzero]
        ring
    · convert (hX.add (hZ.mul hY)).neg using 1
      · rfl
      · simp [rayNumeratorSlope, hzero]
        ring
    · convert ((hZ.pow 2).add_const 1).neg using 1
      · rfl
      · simp [rayNumeratorSlope, hzero]
  have hQ (j : Fin 3) : HasDerivAt (fun s => rayNumerator (line s) j / rayScale (line s))
      (rayQuotientSlope p u j) 0 := by
    have hp : rayScale (line 0) ≠ 0 := (hopf_scale_pos _ _ _).ne'
    simpa only [rayQuotientSlope, hzero] using (hN j).fun_div hD hp
  have hRay : HasDerivAt (fun s => batemanRay t (line s)) (fderiv ℝ (batemanRay t) p u) 0 := by
    have h := ((contDiff_bateman_ray t).differentiable (by simp) p).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h hline (by simp [line])
  have hRayAxis : HasDerivAt (fun s => cartesianCoordinates (batemanRay t (line s)) i)
      (cartesianCoordinates (fderiv ℝ (batemanRay t) p u) i) 0 := by
    fin_cases i
    · exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hasFDerivAt_fst hRay
    · exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hasFDerivAt_fst
        (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hasFDerivAt_snd hRay)
    · exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hasFDerivAt_snd
        (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hasFDerivAt_snd hRay)
  have hBase : HasDerivAt (fun s => cartesianCoordinates (line s) i)
      (cartesianCoordinates u i) 0 := by
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  have hExpr :
      (fun s => cartesianCoordinates (batemanRay t (line s)) i) =
        fun s => cartesianCoordinates (line s) i + (if i = 2 then t else 0) +
          2 * t * (rayNumerator (line s) i / rayScale (line s)) := by
    funext s
    rcases hq : line s with ⟨x, y, z⟩
    fin_cases i <;> simp [batemanRay, rayNumerator, rayScale, cartesianCoordinates, hopfScale]
    all_goals ring
  have h := (hBase.add_const (if i = 2 then t else 0)).add ((hQ i).const_mul (2 * t))
  rw [hExpr] at hRayAxis
  rw [map_sub, Pi.sub_apply, hRayAxis.unique h]
  ring

/-- The forward ray differential is the identity to within an explicit
inverse-radius error at every spatial point. -/
theorem norm_ray_differential_sub_id_le (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ‖fderiv ℝ (batemanRay t) p - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ ≤
      30 * |t| / Real.sqrt (hopfScale p.1 p.2.1 p.2.2) := by
  have hR : 0 < Real.sqrt (rayScale p) := Real.sqrt_pos.mpr (hopf_scale_pos _ _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h (i : Fin 3) :
      |cartesianCoordinates (fderiv ℝ (batemanRay t) p u - u) i| ≤
        (30 * |t| / Real.sqrt (rayScale p)) * ‖u‖ := by
    rw [ray_differential_components, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * |t| * (15 * ‖u‖ / Real.sqrt (rayScale p)) :=
        mul_le_mul_of_nonneg_left (ray_quotient_slope_bound p u _) (by positivity)
      _ = _ := by ring
  simp only [sub_apply, ContinuousLinearMap.id_apply, Prod.norm_def,
    Real.norm_eq_abs]
  change max |(fderiv ℝ (batemanRay t) p u - u).1|
    (max |(fderiv ℝ (batemanRay t) p u - u).2.1| |(fderiv ℝ (batemanRay t) p u - u).2.2|) ≤ _
  exact max_le (h 0) (max_le (h 1) (h 2))

private theorem norm_ray_inverse_differential_le (t : ℝ) (p : Point)
    (hp : 60 * |t| ≤ Real.sqrt (rayScale p)) :
    ‖fderiv ℝ (batemanSliceHomeomorph t).symm (batemanRay t p)‖ ≤ 2 := by
  let E := fderiv ℝ (batemanSliceHomeomorph t).symm (batemanRay t p)
  let D := fderiv ℝ (batemanRay t) p
  let I := ContinuousLinearMap.id ℝ Point
  have hEd : E.comp D = I := fderiv_bateman_slice_inverse_comp_ray t p
  have hd : ‖I - D‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    apply (norm_ray_differential_sub_id_le t p).trans
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (hopf_scale_pos p.1 p.2.1 p.2.2))).mpr
    exact (show 30 * |t| ≤ 1 / 2 * Real.sqrt (rayScale p) by linarith)
  have hs : E = I + E.comp (I - D) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hEd]
    abel
  have hnorm : ‖E‖ ≤ 1 + ‖E‖ * (1 / 2) := by
    conv_lhs => rw [hs]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))
  linarith

private theorem norm_initial_covector_le (p : Point) :
    ‖ranadaInitialCovector p‖ ≤ 3 / (2 * Real.pi * rayScale p) := by
  let d := 2 * Real.pi * rayScale p
  have hd : 0 < d := mul_pos (by positivity) (hopf_scale_pos p.1 p.2.1 p.2.2)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by norm_num) hd.le)
  intro u
  rcases spatial_norm_bounds u with ⟨hu₁, hu₂, hu₃⟩
  let a := ranadaInitialPotential p.1 p.2.1 p.2.2
  have h (j : Fin 3) (v : ℝ) (hv : |v| ≤ ‖u‖) : |a j * v| ≤ (1 / d) * ‖u‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_initial_magnetic_potential_le p.1 p.2.1 p.2.2 j) hv
      (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, ranadaInitialCovector_apply]
  change |a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2| ≤ (3 / d) * ‖u‖
  calc
    _ ≤ (|a 0 * u.1| + |a 1 * u.2.1|) + |a 2 * u.2.2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 / d) * ‖u‖ + (1 / d) * ‖u‖ + (1 / d) * ‖u‖ :=
      add_le_add (add_le_add (h 0 _ hu₁) (h 1 _ hu₂)) (h 2 _ hu₃)
    _ = _ := by ring

/-- Every Cartesian component of the global magnetic potential decays
quadratically in the initial radial coordinate once the inverse ray
differential is uniformly bounded. -/
theorem norm_magnetic_covector_exterior_le (t : ℝ) (p : ℝ × ℝ × ℝ)
    (hp : 60 * |t| ≤ Real.sqrt (hopfScale p.1 p.2.1 p.2.2)) :
    ‖ranadaMagneticCovector t (batemanRay (-t) p)‖ ≤
      6 / (2 * Real.pi * hopfScale p.1 p.2.1 p.2.2) := by
  rw [ranadaMagneticCovector]
  have hx : (batemanSliceHomeomorph (-t)).symm (batemanRay (-t) p) = p :=
    (batemanSliceHomeomorph (-t)).symm_apply_apply p
  rw [hx]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have hinv := norm_ray_inverse_differential_le (-t) p
    (by simpa only [rayScale, abs_neg] using hp)
  have hn : 0 ≤ 3 / (2 * Real.pi * rayScale p) :=
    div_nonneg (by norm_num) (mul_pos (by positivity) (hopf_scale_pos p.1 p.2.1 p.2.2)).le
  calc
    _ ≤ (3 / (2 * Real.pi * rayScale p)) * 2 :=
      mul_le_mul (norm_initial_covector_le p) hinv (norm_nonneg _) hn
    _ = _ := by unfold rayScale; ring

/-- The fixed-time Rañada potential tends to zero in the norm of
Cartesian covectors as the physical position tends to infinity. -/
theorem tendsto_magnetic_covector_at_cartesian_infinity (t : ℝ) :
    Tendsto (ranadaMagneticCovector t) (cobounded (ℝ × ℝ × ℝ)) (𝓝 0) := by
  let c : ℝ := 6 / (2 * Real.pi)
  have hn := tendsto_norm_cobounded_atTop (E := Point)
  have h2 : Tendsto (fun p : Point => ‖p‖ ^ 2) (cobounded _) atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hn
  have hmajor : Tendsto (fun p : Point => c / ‖p‖ ^ 2) (cobounded _) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp h2).const_mul c
  have hforward : Tendsto (fun p : Point => ranadaMagneticCovector t (batemanRay (-t) p))
      (cobounded _) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmajor
    filter_upwards [hn.eventually_ge_atTop (60 * |t| + 1)] with p hp
    have hr := spatial_norm_le_scale_sqrt p
    have hpos : 0 < ‖p‖ := by linarith [abs_nonneg t]
    have hscale : ‖p‖ ^ 2 ≤ rayScale p := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) hr 2
      rwa [Real.sq_sqrt (show 0 ≤ rayScale p from (hopf_scale_pos _ _ _).le)] at hh
    have ht : 60 * |t| ≤ Real.sqrt (rayScale p) := by linarith
    have hb := norm_magnetic_covector_exterior_le t p ht
    apply hb.trans
    rw [← div_div]
    exact div_le_div_of_nonneg_left (show 0 ≤ (6 / (2 * Real.pi) : ℝ) by positivity)
      (pow_pos hpos _) hscale
  let home := batemanSliceHomeomorph (-t)
  have hback : Tendsto home.symm (cobounded Point) (cobounded Point) := by
    rw [Metric.cobounded_eq_cocompact]
    exact home.symm.isClosedEmbedding.tendsto_cocompact
  change Tendsto (fun p : Point => ranadaMagneticCovector t (home p)) (cobounded _) (𝓝 0) at hforward
  have he : (fun p : Point => ranadaMagneticCovector t (home p)) ∘ home.symm =
      ranadaMagneticCovector t := by
    funext p
    exact congrArg (ranadaMagneticCovector t) (home.apply_symm_apply p)
  rw [← he]
  exact hforward.comp hback

end Qatlib.Papers.KnottedLight08.HopfField
