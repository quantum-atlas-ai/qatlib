/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.DBIRotation

@[expose] public section

/-!
# The exact finite-step energy in terms of central moments

This calculation gives a closed form behind Equations (96)–(101)
of arXiv:2412.04554v2. Subtracting the input mean before summing
leaves just the second and third central moments. A signed spectrum
is allowed throughout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DBIMoments

open Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
open Qatlib.Papers.ImagDBrak24.MainResults.DBIRotation

variable {ι : Type} [Fintype ι] {ψ : ι → ℂ} {lam : ι → ℝ} {L : ℝ}

/-- The third central moment of the spectral measure. -/
def third (lam : ι → ℝ) (ψ : ι → ℂ) : ℝ :=
  ∑ i, (lam i - expectedEnergy lam ψ) ^ 3 * weight ψ i

/-- Equations (99) and (100), including the contribution of the mean. -/
theorem third_expansion (lam : ι → ℝ) (hψ : IsState ψ) :
    let E := expectedEnergy lam ψ
    third lam ψ = (∑ i, lam i ^ 3 * weight ψ i) - 3 * E * energyVariance lam ψ - E ^ 3 := by
  intro E
  have hm : ∑ i, weight ψ i = 1 := hψ
  calc
    _ = ∑ i, (lam i ^ 3 * weight ψ i - 3 * E * (lam i ^ 2 * weight ψ i) +
        3 * E ^ 2 * (lam i * weight ψ i) - E ^ 3 * weight ψ i) := by
      unfold third
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold E
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm]
      unfold E energyVariance secondMoment expectedEnergy
      ring

/-- The third moment is bounded in absolute value by twice the spectral
radius bound times the variance. -/
theorem third_bound (hψ : IsState ψ) (hlam : ∀ i, |lam i| ≤ L) :
    |third lam ψ| ≤ 2 * L * energyVariance lam ψ := by
  have he := expectedEnergy_mem hψ (fun i => abs_le.mp (hlam i))
  let E := expectedEnergy lam ψ
  rw [energyVariance_centered lam hψ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hb : |lam i - E| ≤ 2 * L :=
    (abs_sub _ _).trans ((add_le_add (hlam i) (abs_le.mpr he)).trans_eq (two_mul L).symm)
  have hw : 0 ≤ weight ψ i := Complex.normSq_nonneg _
  rw [abs_mul, abs_of_nonneg hw, abs_pow, pow_succ, sq_abs, mul_comm (_ ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg _) hw)

/-- Both the second moment and the variance are controlled by the spectrum. -/
theorem moment_bound (hψ : IsState ψ) (hlam : ∀ i, |lam i| ≤ L) :
    energyVariance lam ψ ≤ secondMoment lam ψ ∧ secondMoment lam ψ ≤ L ^ 2 := by
  refine ⟨sub_le_self _ (sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ i, L ^ 2 * weight ψ i := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hlam i) 2
    _ = _ := by rw [← Finset.mul_sum, show ∑ i, weight ψ i = 1 from hψ, mul_one]

private theorem sinc_double (x : ℝ) :
    Real.sinc (2 * x) = Real.cos x * Real.sinc x := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) h), Real.sinc_of_ne_zero h,
    Real.sin_two_mul]
  field_simp

variable [DecidableEq ι]

/-- Exact energy change, valid for both signs of time and all variances. -/
theorem energy_change (lam : ι → ℝ) (hψ : IsState ψ) (s : ℝ) :
    let V := energyVariance lam ψ
    let x := s * Real.sqrt V
    expectedEnergy lam (dbiStep lam s ψ) - expectedEnergy lam ψ =
      -2 * s * Real.sinc (2 * x) * V + s ^ 2 * Real.sinc x ^ 2 * third lam ψ := by
  intro V x
  let E := expectedEnergy lam ψ
  let a := Real.cos x
  let b := s * Real.sinc x
  rw [← spectral_center_sum lam (step_normalized lam hψ s)]
  calc
    _ = ∑ i, (a ^ 2 * ((lam i - E) * weight ψ i) -
        2 * a * b * ((lam i - E) ^ 2 * weight ψ i) +
        b ^ 2 * ((lam i - E) ^ 3 * weight ψ i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [probability lam hψ s]
      dsimp only [a, b, E, x, V]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, spectral_center_sum lam hψ,
        ← energyVariance_centered lam hψ, sinc_double]
      unfold a b E V third
      ring

end Qatlib.Papers.ImagDBrak24.MainResults.DBIMoments
