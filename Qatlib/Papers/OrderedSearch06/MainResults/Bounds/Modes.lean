/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Transcript
public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Mean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Fourier identities for the reciprocal-gap comparison estimate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

/-- The cosine modes at distinct integer frequencies have zero average. -/
theorem cosine (i j : Fin n) :
    (∫ x in (0:ℝ)..2*π, Real.cos ((j.val-(i.val:ℝ))*x)) =
      if i = j then 2*π else 0 := by
  by_cases h : i = j
  · subst j
    simp
  have hd : (j.val:ℝ)-i.val ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show j.val ≠ i.val from fun he => h (Fin.ext he.symm)))
  rw [ite_eq_right h,intervalIntegral.integral_comp_mul_left Real.cos hd,integral_cos]
  have hs := Real.sin_int_mul_two_pi_sub 0 ((j.val:ℤ)-i.val)
  push_cast at hs
  simpa using congrArg (fun z : ℝ => ((j.val:ℝ)-i.val)⁻¹ * z) hs

/-- The reciprocal kernel is a sine coefficient of the linear ramp
from π to −π. Its absolute multiplier is therefore at most π. -/
theorem sine (i j : Fin n) (h : i < j) :
    (∫ x in (0:ℝ)..2*π, (π-x)*Real.sin ((j.val-(i.val:ℝ))*x)) =
      2*π / (j.val-(i.val:ℝ)) := by
  let d := (j.val:ℝ)-i.val
  have hd : d ≠ 0 := (sub_pos.mpr (by exact_mod_cast (Fin.lt_def.mp h) :
    (i.val:ℝ) < j.val)).ne'
  have he : Real.cos (d*(2*π)) = 1 := by
    simpa [d] using Real.cos_int_mul_two_pi ((j.val:ℤ)-i.val)
  have hc : (∫ x in (0:ℝ)..2*π, Real.cos (d*x)) = 0 :=
    (cosine i j).trans (ite_eq_right h.ne)
  have ht := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := 2*π)
    (u := fun x => x-π) (u' := fun _ => (1:ℝ))
    (v := fun x => Real.cos (d*x)) (v' := fun x => -Real.sin (d*x)*d)
    (fun x _ => (hasDerivAt_id' x).sub_const _)
    (fun x _ => by simpa using ((hasDerivAt_id' x).const_mul d).cos)
    (by exact continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [he,mul_zero,Real.cos_zero,one_mul,hc] at ht
  change (∫ x in (0:ℝ)..2*π, (π-x)*Real.sin (d*x)) = 2*π/d
  rw [eq_div_iff hd,← intervalIntegral.integral_mul_const]
  simp_rw [show ∀ x : ℝ, (π-x)*Real.sin (d*x)*d =
    (x-π)*(-Real.sin (d*x)*d) from fun x => by ring]
  rw [ht]
  ring

/-- Two real Fourier sums paired through the ramp have magnitude
bounded by their joint squared norm times π. -/
theorem determinant (a b c d x : ℝ) (hx : x ∈ Set.Icc 0 (2*π)) :
    2*((π-x)*(a*d-b*c)) ≤ π*((a^2+b^2)+(c^2+d^2)) := by
  have h : |2*(a*d-b*c)| ≤ (a^2+b^2)+(c^2+d^2) := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
    · nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
  have ht : |π-x| ≤ π := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  rw [mul_left_comm]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul ht h (abs_nonneg _) Real.pi_pos.le))

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
