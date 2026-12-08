/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

@[expose] public section

/-!
# Multilinear extrapolation from a finite sign cube

Affine weights interpolate each monomial without a restriction on the
input coordinates. Their summed absolute mass is the product of the
coordinate extrapolation factors, proving Claim 5.1 of the fixed
Raz–Tal report.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open scoped BigOperators
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

/-- The one-coordinate affine interpolation weight of the decoded sign. -/
private noncomputable def signWeight (z : ℝ) (b : Bool) : ℝ := (1 + signVal b * z) / 2

/-- The two affine weights always sum to one. -/
private theorem weights_sum (z : ℝ) : (∑ b : Bool, signWeight z b) = 1 := by
  simp [signWeight, signVal]
  ring

/-- Weighting the two decoded signs returns the interpolation coordinate. -/
private theorem weighted_sign_sum (z : ℝ) :
    (∑ b : Bool, signVal b * signWeight z b) = z := by
  simp [signWeight, signVal]
  ring

/-- The sum of absolute affine weights accounts for extrapolation outside the unit interval. -/
private theorem abs_weights_sum (z : ℝ) :
    (∑ b : Bool, |signWeight z b|) = max 1 |z| := by
  have h : (∑ b : Bool, |signWeight z b|) = (|1 + z| + |1 - z|) / 2 := by
    simp [signWeight, signVal, abs_div]
    ring_nf
  rw [h]
  rcases le_total z (-1) with hlo | hlo
  · rw [abs_of_nonpos (show 1 + z ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ 1 - z by linarith),
      abs_of_nonpos (show z ≤ 0 by linarith), max_eq_right (show 1 ≤ -z by linarith)]
    ring
  · rcases le_total 1 z with hhi | hhi
    · rw [abs_of_nonneg (show 0 ≤ 1 + z by linarith), abs_of_nonpos (show 1 - z ≤ 0 by linarith),
        abs_of_nonneg (show 0 ≤ z by linarith), max_eq_right hhi]
      ring
    · rw [abs_of_nonneg (show 0 ≤ 1 + z by linarith), abs_of_nonneg (show 0 ≤ 1 - z by linarith),
        max_eq_left (abs_le.mpr ⟨hlo, hhi⟩)]
      ring

/-- Tensor interpolation evaluates each square-free coordinate monomial. -/
private theorem weighted_monomial {I : Type} [Fintype I] [DecidableEq I] (z : I → ℝ) (S : Finset I) :
    (∑ b : I → Bool, (∏ i ∈ S, signVal (b i)) * ∏ i, signWeight (z i) (b i)) =
      ∏ i ∈ S, z i := by
  classical
  let f (i : I) (b : Bool) :=
    if i ∈ S then signVal b * signWeight (z i) b else signWeight (z i) b
  have hFact (b : I → Bool) :
      (∏ i ∈ S, signVal (b i)) * (∏ i, signWeight (z i) (b i)) = ∏ i, f i (b i) := by
    have hFilter : (∏ i ∈ S, signVal (b i)) = ∏ i, if i ∈ S then signVal (b i) else 1 := by
      rw [← Finset.prod_filter]
      simp
    rw [hFilter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [f, hi]
  have hAxis (i : I) : (∑ b : Bool, f i b) = if i ∈ S then z i else 1 := by
    by_cases hi : i ∈ S
    · simpa [f, hi] using weighted_sign_sum (z i)
    · simpa [f, hi] using weights_sum (z i)
  simp_rw [hFact]
  have hSep : (∑ b : I → Bool, ∏ i, f i (b i)) = ∏ i, ∑ b : Bool, f i b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [hSep, hAxis]
  rw [← Finset.prod_filter]
  simp

/-- A real multilinear polynomial equals its tensor interpolation expression for every input. -/
private theorem sign_cube_interpolation {I : Type} [Fintype I] [DecidableEq I] (c : Finset I → ℝ) (z : I → ℝ) :
    mlextOfCoeff c z = ∑ b : I → Bool,
      mlextOfCoeff c (fun i => signVal (b i)) * ∏ i, signWeight (z i) (b i) := by
  classical
  unfold mlextOfCoeff
  symm
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, weighted_monomial]

/-- Claim 5.1 for any finite multilinear polynomial bounded by one on the sign cube. -/
theorem multilinear_cube_bound {I : Type} [Fintype I] (c : Finset I → ℝ)
    (h : ∀ b : I → Bool, |mlextOfCoeff c (fun i => signVal (b i))| ≤ 1) (z : I → ℝ) :
    |mlextOfCoeff c z| ≤ ∏ i, max 1 |z i| := by
  classical
  rw [sign_cube_interpolation]
  calc
    _ ≤ ∑ b : I → Bool, |mlextOfCoeff c (fun i => signVal (b i)) * ∏ i, signWeight (z i) (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : I → Bool, ∏ i, |signWeight (z i) (b i)| := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_of_le_one_left (Finset.prod_nonneg (fun i _ => abs_nonneg _)) (h b)
    _ = ∏ i, max 1 |z i| := by
      rw [← show (∏ i, ∑ b : Bool, |signWeight (z i) b|) = ∑ b : I → Bool, ∏ i, |signWeight (z i) (b i)| by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
      simp_rw [abs_weights_sum]

end Qatlib.Papers.BQPvsPHRaz18.OracleSep
