/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AdiabBounds06.MainResults.GapTheorems
public import Qatlib.Papers.AdiabPower02.GapExamples.SearchGap
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The inverse-cube gap integral for linear search interpolation

[JansenRuskaiSeiler2007], §VI, Eq. (23), gives a scalar gap along the linear path
between the uniform and marked projectors. For a search space of size `N`, its inverse
cube integrates to exactly `N`. This evaluates the integral multiplying the squared
Hamiltonian speed in Theorem 3. The transition amplitude also requires that theorem's
operator estimate.
-/

public section

namespace Qatlib.Papers.AdiabBounds06.MainResults

open Qatlib.Papers.AdiabPower02.GapExamples

/-- On the linear search path, the integral of the inverse cubed gap equals the search
space size. The scalar identity holds for every real `N ≥ 1`. -/
theorem integral_inv_cube_search_gap {N : ℝ} (hN : 1 ≤ N) :
    (∫ s in (0 : ℝ)..1, 1 / searchGap N s ^ 3) = N := by
  have hNpos : 0 < N := by linarith
  have hpos (s : ℝ) : 0 < searchGap N s :=
    Real.sqrt_pos.mpr (div_pos (searchNum_pos hN s) hNpos)
  have hder (s : ℝ) :
      HasDerivAt (fun u => N * (u - 1 / 2) / searchGap N u)
        (1 / searchGap N s ^ 3) s := by
    have hquad := ((hasDerivAt_const s N).add
      ((((hasDerivAt_id s).pow 2).sub (hasDerivAt_id s)).const_mul (4 * (N - 1)))).div_const N
    have hgap := hquad.sqrt (div_pos (searchNum_pos hN s) hNpos).ne'
    change HasDerivAt (searchGap N) _ s at hgap
    have hquot := ((((hasDerivAt_id s).sub_const (1 / 2)).const_mul N).div hgap (hpos s).ne')
    convert hquot using 1
    · rfl
    have hs := searchGap_sq hN s
    field_simp [hNpos.ne'] at hs
    simp only [id_eq, zero_add, mul_one, Nat.reduceSub, pow_one]
    change 1 / searchGap N s ^ 3 = (N * searchGap N s - N * (s - 1 / 2) *
      (4 * (N - 1) * (2 * s - 1) / N / (2 * searchGap N s))) / searchGap N s ^ 2
    field_simp [hNpos.ne', (hpos s).ne']
    nlinarith [hs]
  have hc : Continuous (searchGap N) := by unfold searchGap; fun_prop
  have hi : Continuous (fun s => 1 / searchGap N s ^ 3) :=
    continuous_const.div (hc.pow 3) (fun s => pow_ne_zero _ (hpos s).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hi.intervalIntegrable 0 1)]
  simp [searchGap, hNpos.ne']
  ring

open scoped Matrix.Norms.L2Operator

/-- For a linear path of constant speed matrix D and band multiplicity one, the
explicit right side in Theorem 3 at the endpoint can be evaluated with the search gap.
The two endpoint contributions are each the norm of D. -/
theorem linear_search_gap_bound_value {N : ℝ} (hN : 1 ≤ N) (τ : ℝ)
    {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    Qatlib.Papers.AdiabBounds06.MainResults.A_gap τ (fun _ => 1) (searchGap N)
      (fun _ => D) (fun _ => 0) 1 = (2 * ‖D‖ + 7 * ‖D‖ ^ 2 * N) / τ := by
  have hNpos : 0 < N := by linarith
  have hg0 : searchGap N 0 = 1 := by simp [searchGap, hNpos.ne']
  have hg1 : searchGap N 1 = 1 := by simp [searchGap, hNpos.ne']
  simp only [Qatlib.Papers.AdiabBounds06.MainResults.A_gap,
    Qatlib.Papers.AdiabBounds06.MainResults.upperBound, hg0, hg1, one_pow, div_one,
    one_mul, norm_zero, zero_div, zero_add, Real.sqrt_one, mul_one]
  have hfactor (s : ℝ) : 7 * ‖D‖ ^ 2 / searchGap N s ^ 3 =
      (7 * ‖D‖ ^ 2) * (1 / searchGap N s ^ 3) := by ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul, integral_inv_cube_search_gap hN]
  ring

end Qatlib.Papers.AdiabBounds06.MainResults
