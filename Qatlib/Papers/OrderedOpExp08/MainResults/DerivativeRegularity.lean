/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Derivative regularity in the Taylor remainder

The real coefficient of the scalar anti-Hermitian example is
`x² sin (1/x²)`, with value zero at the origin. It is differentiable everywhere,
but its derivative is unbounded on the unit interval. The smooth comparison
gives the compactness hypothesis needed for a finite derivative maximum.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Qatlib.Papers.OrderedOpExp08.MainResults

/-- The real coefficient of the differentiable scalar generator. -/
noncomputable def oscillatoryCoefficient (x : ℝ) : ℝ := x ^ 2 * Real.sin ((x ^ 2)⁻¹)

/-- The coefficient vanishes to first order at the origin. -/
theorem oscillatory_hasDerivAt_zero : HasDerivAt oscillatoryCoefficient 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun x : ℝ => ‖x‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds)
  apply squeeze_zero_norm _ hlim
  intro x
  rw [slope_def_field]
  simp only [oscillatoryCoefficient, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    sub_zero]
  by_cases hx : x = 0
  · simp [hx]
  · rw [show x ^ 2 * Real.sin ((x ^ 2)⁻¹) / x = x * Real.sin ((x ^ 2)⁻¹) by
      field_simp]
    rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

/-- Off the origin the derivative has the oscillatory inverse-linear term. -/
theorem oscillatory_hasDerivAt_of_ne_zero (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt oscillatoryCoefficient
      (2 * x * Real.sin ((x ^ 2)⁻¹) - (2 / x) * Real.cos ((x ^ 2)⁻¹)) x := by
  have hs := (hasDerivAt_id x).pow 2
  have hc := (Real.hasDerivAt_sin ((x ^ 2)⁻¹)).comp x (hs.inv (pow_ne_zero _ hx))
  convert hs.mul hc using 1
  · rfl
  · simp
    field_simp
    ring

/-- The scalar coefficient is differentiable everywhere on the real line. -/
theorem oscillatory_differentiable : Differentiable ℝ oscillatoryCoefficient := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact oscillatory_hasDerivAt_zero.differentiableAt
  · exact (oscillatory_hasDerivAt_of_ne_zero x hx).differentiableAt

/-- Where the inverse square is an integer multiple of `2π`, the coefficient is zero
and the derivative has magnitude `2/x`. -/
theorem oscillatory_sample (n : ℕ) (x : ℝ) (hx : 0 < x)
    (hphase : (x ^ 2)⁻¹ = n * (2 * Real.pi)) :
    oscillatoryCoefficient x = 0 ∧ |deriv oscillatoryCoefficient x| = 2 / x := by
  have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  have hd := (oscillatory_hasDerivAt_of_ne_zero x (ne_of_gt hx)).deriv
  rw [hphase, hs, Real.cos_nat_mul_two_pi] at hd
  simp [oscillatoryCoefficient, hphase, hs, hd, abs_of_nonneg (by positivity : 0 ≤ 2 / x)]

/-- No finite bound controls the generator derivative on the closed unit interval. -/
theorem oscillatory_derivative_unbounded (B : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, oscillatoryCoefficient x = 0 ∧
      B < |deriv oscillatoryCoefficient x| := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((max B 0 + 1) ^ 2)
  let u : ℝ := n * (2 * Real.pi)
  have hp : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hb : 0 ≤ max B 0 := le_max_right _ _
  have hn' : 1 < (n : ℝ) := by nlinarith
  have hu : (n : ℝ) ≤ u := by
    exact le_mul_of_one_le_right (by positivity) hp.le
  have hupos : 0 < u := by linarith
  have hsq := Real.sq_sqrt hupos.le
  have hspos := Real.sqrt_pos.2 hupos
  have hlarge : max B 0 + 1 < Real.sqrt u := by nlinarith
  let x := (Real.sqrt u)⁻¹
  have hx : 0 < x := inv_pos.mpr hspos
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hxphase : (x ^ 2)⁻¹ = u := by rw [show x = (Real.sqrt u)⁻¹ from rfl, inv_pow, inv_inv, hsq]
  obtain ⟨hz, hd⟩ := oscillatory_sample n x hx hxphase
  refine ⟨x, ⟨hx.le, hx1⟩, hz, ?_⟩
  rw [hd, show x = (Real.sqrt u)⁻¹ from rfl, div_inv_eq_mul]
  linarith [le_max_left B 0]

/-- The scalar `T₂ = H' + H²` for the generator `H = -i f`, where `f` is
the real oscillatory coefficient. -/
noncomputable def oscillatoryTaylorSecond (x : ℝ) : ℂ :=
  -Complex.I * ((deriv oscillatoryCoefficient x : ℝ) : ℂ) - (oscillatoryCoefficient x : ℂ) ^ 2

/-- Multiplication by the unit-modulus scalar propagator leaves the second Taylor
coefficient unbounded, so the printed remainder maximum is unavailable. -/
theorem oscillatory_taylor_second_unbounded (U : ℝ → ℂ) (hU : ∀ x, ‖U x‖ = 1) (B : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, B < ‖oscillatoryTaylorSecond x * U x‖ := by
  obtain ⟨x, hx, hz, hd⟩ := oscillatory_derivative_unbounded B
  refine ⟨x, hx, ?_⟩
  simpa [oscillatoryTaylorSecond, hz, norm_mul, hU x, Complex.norm_real, Real.norm_eq_abs] using hd

/-- A continuously differentiable coefficient has an attained derivative bound on a compact interval. -/
theorem smooth_derivative_has_max (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (a b : ℝ) (hab : a ≤ b) :
    ∃ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv f y| ≤ |deriv f x| := by
  have hc : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.abs.continuousOn

/-- The smooth quadratic comparison attains its first-order Taylor remainder bound. -/
theorem quadratic_remainder_attains_bound :
    let f : ℝ → ℝ := fun x => 1 + x + x ^ 2
    f 1 - (f 0 + deriv f 0) = |deriv (deriv f) 1| / 2 := by
  dsimp
  have h (x : ℝ) : deriv (fun t : ℝ => 1 + t + t ^ 2) x = 1 + 2 * x := by
    have hp := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
      ((hasDerivAt_id x).pow 2)
    change HasDerivAt (fun t : ℝ => 1 + t + t ^ 2) _ x at hp
    rw [hp.deriv]
    simp
  rw [h, funext h]
  have h' := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (1 : ℝ)).const_mul 2)
  change HasDerivAt (fun x : ℝ => 1 + 2 * x) _ 1 at h'
  rw [h'.deriv]
  norm_num

end Qatlib.Papers.OrderedOpExp08.MainResults
