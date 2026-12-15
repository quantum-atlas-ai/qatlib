/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.BoundaryCanon.BoundaryRootDeflationComp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Exterior Schwarz representation for the canonical complement

The exterior formula in Theorem 2 of [arXiv:2406.04246v2](https://arxiv.org/abs/2406.04246v2)
follows by reflecting the inner Schwarz kernel and using the polynomial identity
determined by the unit-circle completion.
-/

set_option autoImplicit false
set_option warningAsError true

open Polynomial
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- A unit-circle point is conjugated by taking its multiplicative inverse. -/
private theorem star_eq_inv_on_circle (z : ℂ) (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn]
  change (starRingEnd ℂ) z * z = 1
  rw [Complex.conj_mul',hz]
  norm_num

/-- The norm-one locus contains an infinite parametrized circle. -/
theorem infinite_circle_points : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  let : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
    Set.infinite_coe_iff.mpr (Set.Ioc_infinite (by linarith [Real.pi_pos]))
  let : Infinite Circle := Infinite.of_injective Circle.argEquiv.symm Circle.argEquiv.symm.injective
  exact (Set.infinite_range_of_injective (f := fun z : Circle => (z:ℂ)) Subtype.val_injective).mono
    (by rintro _ ⟨x,rfl⟩; exact x.norm_coe)

/-- Clearing the inverse power in the conjugate polynomial produces an ordinary
degree-`d` reflection identity. -/
private theorem eval_conj_reflect (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d)
    (z : ℂ) (hz : z ≠ 0) :
    (reflect d (p.map (starRingEnd ℂ))).eval z = star (p.eval ((star z)⁻¹))*z^d := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  have hpd : (p.map (starRingEnd ℂ)).natDegree ≤ d := by
    rwa [Polynomial.natDegree_map_eq_of_injective star_injective]
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d (p.map (starRingEnd ℂ)) hpd
  simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id] at h
  have he := Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) ((star z)⁻¹)
  simp only [map_inv₀, starRingEnd_apply, star_star] at he
  rw [he] at h
  rw [inv_pow, ← div_eq_mul_inv] at h
  exact (div_eq_iff (pow_ne_zero d hz)).mp h

/-- Clearing the inverse powers in the circle completion gives an ordinary
polynomial identity with degree-`d` reflections. -/
theorem circle_completion_reflect_identity {p q : Polynomial ℂ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖^2+‖q.eval z‖^2=1) :
    X^d = p*reflect d (p.map (starRingEnd ℂ)) +
      q*reflect d (q.map (starRingEnd ℂ)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply infinite_circle_points.mono
  intro t ht
  change ‖t‖ = 1 at ht
  change (X^d : Polynomial ℂ).eval t = _
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  have hi := star_eq_inv_on_circle t ht
  have hm : p.eval t * star (p.eval t) + q.eval t * star (q.eval t) = 1 := by
    rw [mul_comm (p.eval t),mul_comm (q.eval t)]
    change (starRingEnd ℂ) (p.eval t) * p.eval t +
      (starRingEnd ℂ) (q.eval t) * q.eval t = 1
    rw [Complex.conj_mul',Complex.conj_mul']
    exact_mod_cast hunit t ht
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_conj_reflect p d hp t ht0,
    eval_conj_reflect q d hq t ht0,hi,inv_inv]
  rw [← mul_assoc,← mul_assoc,← add_mul,hm,one_mul]

/-- A unit-circle squared-modulus identity extends off the circle as the
Laurent polynomial completion identity at all nonzero arguments. -/
theorem circle_completion_laurent_identity {p q : Polynomial ℂ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖^2+‖q.eval z‖^2=1)
    (z : ℂ) (hz : z ≠ 0) :
    p.eval z * star (p.eval ((star z)⁻¹)) +
      q.eval z * star (q.eval ((star z)⁻¹)) = 1 := by
  have he := circle_completion_reflect_identity hp hq hunit
  have h := congrArg (fun f : Polynomial ℂ => f.eval z) he
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_conj_reflect p d hp z hz,
    eval_conj_reflect q d hq z hz] at h
  rw [← mul_assoc,← mul_assoc,← add_mul] at h
  exact mul_right_cancel₀ (pow_ne_zero d hz) (by simpa only [one_mul] using h.symm)

/-- The angular Schwarz integral uses log squared modulus of the deflated
complement as its real boundary density. -/
noncomputable def schwarzProfileIntegral (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (1/(4*Real.pi) : ℝ) •
    (∫ θ : ℝ in 0..2*Real.pi,
      (Complex.exp (θ*Complex.I)+z)/(Complex.exp (θ*Complex.I)-z)*((f (Complex.exp (θ*Complex.I)) : ℝ) : ℂ))

/-- Conjugation swaps the interior kernel at the reciprocal conjugate point
with the negative exterior Schwarz kernel. -/
private theorem star_reflected_kernel (t z : ℂ) (ht : ‖t‖ = 1) (hz : 1 < ‖z‖) :
    star ((t+(star z)⁻¹)/(t-(star z)⁻¹)) = -((t+z)/(t-z)) := by
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; norm_num)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hn : t ≠ z := by intro h; rw [← h, ht] at hz; linarith
  have hni : t⁻¹ ≠ z⁻¹ := inv_injective.ne hn
  rw [star_div₀,star_add,star_sub,star_inv₀,star_star]
  rw [star_eq_inv_on_circle t ht]
  field_simp [ht0,hz0,sub_ne_zero.mpr hn,sub_ne_zero.mpr hni]
  ring

/-- Reflection across the unit circle changes the sign of the conjugated
Schwarz integral of a real boundary density. -/
theorem schwarz_profile_reflect (f : ℂ → ℝ) (z : ℂ) (hz : 1 < ‖z‖) :
    star (schwarzProfileIntegral f ((star z)⁻¹)) = -schwarzProfileIntegral f z := by
  have hle : (0:ℝ) ≤ 2*Real.pi := by positivity
  unfold schwarzProfileIntegral
  rw [star_smul, star_trivial, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  change (1/(4*Real.pi) : ℝ) •
    (star (∫ θ : ℝ in Set.Ioc 0 (2*Real.pi), (_ : ℂ))) = _
  have commute (g : ℝ → ℂ) :
      star (∫ θ in Set.Ioc 0 (2 * Real.pi), g θ) =
        ∫ θ in Set.Ioc 0 (2 * Real.pi), star (g θ) :=
    (integral_conj
      (μ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) (f := g)).symm
  rw [commute]
  have integrand (θ : ℝ) :
      star (((Complex.exp (θ * Complex.I) + (star z)⁻¹) /
          (Complex.exp (θ * Complex.I) - (star z)⁻¹)) *
          (f (Complex.exp (θ * Complex.I)) : ℂ)) =
        -(((Complex.exp (θ * Complex.I) + z) /
          (Complex.exp (θ * Complex.I) - z)) *
          (f (Complex.exp (θ * Complex.I)) : ℂ)) := by
    have real_star (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
      exact Complex.conj_ofReal x
    rw [star_mul, star_reflected_kernel _ z (Complex.norm_exp_ofReal_mul_I θ) hz,
      real_star, mul_neg, mul_comm (f (Complex.exp (θ * Complex.I)) : ℂ)]
  simp_rw [integrand, MeasureTheory.integral_neg, smul_neg]

/-- The exact exterior contour formula for a nonzero normalized canonical
complement. The global phase accounts for the positive-at-zero convention. -/
theorem source_exterior_schwarz {p q : Polynomial ℂ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : BoundaryCanonical p q d) (hq : q ≠ 0)
    (z : ℂ) (hz : 1 < ‖z‖) :
    let w := (star z)⁻¹
    let f := fun t => Real.log (boundaryComplementProfile q t)
    q.eval z = boundaryComplementQuotientPhase q *
      ((1-p.eval z*star (p.eval w))/star ((boundaryComplementFactor q).eval w)) *
      Complex.exp (schwarzProfileIntegral f z) := by
  dsimp only
  let w := (star z)⁻¹
  let F := boundaryComplementFactor q
  let R := boundaryComplementNormalizedQuotient q
  let ζ := boundaryComplementQuotientPhase q
  let f := fun t => Real.log (boundaryComplementProfile q t)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hw : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_inv,norm_star]
    exact inv_lt_one_of_one_lt₀ hz
  obtain ⟨_,_,hfac,hζ,_,hr,hi,hn,_⟩ := boundaryRootDeflation p q d hc hq
  have he : R.eval w = Complex.exp (schwarzProfileIntegral f w) :=
    polynomial_normalized_disk_schwarz R hr hi hn w hw
  have hfacw : q.eval w = ζ*F.eval w*R.eval w := by
    simpa only [eval_mul,eval_C] using congrArg (fun a : Polynomial ℂ => a.eval w) hfac
  have hqw : q.eval w ≠ 0 := (hc.2.2.resolve_left hq).2.2 w hw
  have hF : F.eval w ≠ 0 := by
    intro hf
    apply hqw
    rw [hfacw,hf,mul_zero,zero_mul]
  have hFstar : star (F.eval w) ≠ 0 := by simpa using hF
  have hζunit : ζ * star ζ = 1 := by
    rw [mul_comm]
    change (starRingEnd ℂ) ζ * ζ = 1
    rw [Complex.conj_mul',hζ]
    norm_num
  have hRstar : star (R.eval w) = Complex.exp (-schwarzProfileIntegral f z) := by
    rw [he, Complex.star_def, ← Complex.exp_conj]
    change Complex.exp (star (schwarzProfileIntegral f w)) = _
    rw [schwarz_profile_reflect f z hz]
  have hmain := circle_completion_laurent_identity hp hc.1 hc.2.1 z hz0
  change p.eval z*star (p.eval w)+q.eval z*star (q.eval w)=1 at hmain
  have hqMain : q.eval z*(star ζ*star (F.eval w)*Complex.exp (-schwarzProfileIntegral f z)) =
      1-p.eval z*star (p.eval w) := by
    rw [hfacw,star_mul,star_mul,hRstar] at hmain
    linear_combination hmain
  change q.eval z = ζ*((1-p.eval z*star (p.eval w))/star (F.eval w))*
    Complex.exp (schwarzProfileIntegral f z)
  rw [← hqMain, Complex.exp_neg]
  calc
    q.eval z = q.eval z * (ζ * star ζ) := by rw [hζunit,mul_one]
    _ = _ := by
      field_simp [hFstar, Complex.exp_ne_zero (schwarzProfileIntegral f z)]

end Qatlib.Papers.CompQSPBernt25.MainResults
