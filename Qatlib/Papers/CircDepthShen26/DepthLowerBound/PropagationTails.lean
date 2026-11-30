/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Qatlib.Papers.CircDepthShen26.DepthLowerBound.Model
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential tails from matching low powers

[ShenEtAl2026CircDepth], Lemma 18
([arXiv v2](https://arxiv.org/abs/2610.01839v2)).
On a complete complex Hilbert space, agreement of low powers on the initial
vector cancels the corresponding terms of the evolution series. The same
argument bounds evolution observed through a receiver projection that
annihilates those powers. The norms are the Hilbert norm on vectors and the
induced operator norm on bounded operators. Verifying the power hypotheses
for a particular lattice Hamiltonian requires a separate locality argument.
-/

public section

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.CircDepthShen26.DepthLowerBound

open Qatlib.Papers.CircDepthShen26.DepthLowerBound (expTail)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Multiplication by the imaginary time parameter scales the generator's
spectral-norm bound by the absolute value of time. -/
private theorem norm_time_smul_le (K : E →L[ℂ] E) (t : ℝ) {Λ : ℝ} (hK : ‖K‖ ≤ Λ) :
    ‖(-(t : ℂ) * Complex.I) • K‖ ≤ Λ * |t| := by
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_comm Λ]
  exact mul_le_mul_of_nonneg_left hK (abs_nonneg _)

/-- The terms of the operator exponential whose degree is below `b`. -/
private noncomputable def expPolynomial (A : E →L[ℂ] E) (b : ℕ) : E →L[ℂ] E :=
  ∑ j ∈ Finset.range b, (j.factorial : ℂ)⁻¹ • A ^ j

variable [CompleteSpace E]

/-- The spectral-norm error of truncating the exponential is bounded by the
scalar factorial tail at any upper bound for the generator's norm. -/
private theorem norm_exp_sub_polynomial_le (A : E →L[ℂ] E) {r : ℝ} (hA : ‖A‖ ≤ r)
    (b : ℕ) :
    ‖NormedSpace.exp A - expPolynomial A b‖ ≤ expTail b r := by
  let term (j : ℕ) : E →L[ℂ] E := (j.factorial : ℂ)⁻¹ • A ^ j
  let major (j : ℕ) : ℝ := r ^ j / (j.factorial : ℝ)
  have hsum : HasSum term (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hsplit : expPolynomial A b + (∑' j : ℕ, term (j + b)) = NormedSpace.exp A :=
    (hsum.summable.sum_add_tsum_nat_add b).trans hsum.tsum_eq
  have hexp : NormedSpace.exp A - expPolynomial A b = ∑' j : ℕ, term (j + b) := by
    rw [← hsplit, add_sub_cancel_left]
  have hmajor : Summable (fun j => major (j + b)) :=
    (summable_nat_add_iff b).2 (Real.summable_pow_div_factorial r)
  have hbound (j : ℕ) : ‖term j‖ ≤ major j := by
    change ‖(j.factorial : ℂ)⁻¹ • A ^ j‖ ≤ r ^ j / (j.factorial : ℝ)
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases j with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ j =>
      exact (norm_pow_le' A (Nat.succ_pos _)).trans
        (pow_le_pow_left₀ (norm_nonneg A) hA _)
  have hnorm := Summable.of_nonneg_of_le (fun j => norm_nonneg (term (j + b)))
    (fun j => hbound (j + b)) hmajor
  have hcut : Summable (fun j => if b ≤ j then major j else 0) := by
    convert (Real.summable_pow_div_factorial r).indicator {j | b ≤ j} using 1
    funext j
    by_cases hj : b ≤ j <;> simp [Set.indicator, hj, major]
  have hsplitTail := hcut.sum_add_tsum_nat_add b
  have hlo : (∑ j ∈ Finset.range b, if b ≤ j then major j else 0) = 0 := by
    exact Finset.sum_eq_zero fun j hj => by simp [Nat.not_le_of_lt (Finset.mem_range.mp hj)]
  rw [hlo, zero_add] at hsplitTail
  rw [hexp]
  calc
    _ ≤ ∑' j : ℕ, ‖term (j + b)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, major (j + b) := hnorm.tsum_le_tsum (fun j => hbound (j + b)) hmajor
    _ = _ := by simpa [Nat.le_add_left, expTail, major] using hsplitTail

/-- A contractive receiver, including any orthogonal projection, has
exponentially generated signal bounded by the factorial tail once all
powers of degree below the cutoff vanish at the receiver. -/
theorem projected_evolution_norm_le_exp_tail
    (K P : E →L[ℂ] E) (ψ : E) (hψ : ‖ψ‖ = 1) (t : ℝ)
    {Λ : ℝ} (hK : ‖K‖ ≤ Λ) (hP : ‖P‖ ≤ 1) (b : ℕ)
    (hzero : ∀ j < b, P ((K ^ j) ψ) = 0) :
    ‖P (NormedSpace.exp ((-(t : ℂ) * Complex.I) • K) ψ)‖ ≤ expTail b (Λ * |t|) := by
  let A := (-(t : ℂ) * Complex.I) • K
  have hz : P (expPolynomial A b ψ) = 0 := by
    simp only [expPolynomial, sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [show A ^ j = (-(t : ℂ) * Complex.I) ^ j • K ^ j by exact smul_pow ..]
      simp only [smul_apply, map_smul, hzero j (Finset.mem_range.mp hj),
        smul_zero]
  have hremainder := norm_exp_sub_polynomial_le A (norm_time_smul_le K t hK) b
  calc
    _ = ‖P ((NormedSpace.exp A - expPolynomial A b) ψ)‖ := by
      change ‖P (NormedSpace.exp A ψ)‖ = _
      rw [sub_apply, map_sub, hz, sub_zero]
    _ ≤ ‖(NormedSpace.exp A - expPolynomial A b) ψ‖ :=
      (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
    _ ≤ ‖NormedSpace.exp A - expPolynomial A b‖ := by
      simpa [hψ] using (NormedSpace.exp A - expPolynomial A b).le_opNorm ψ
    _ ≤ _ := hremainder

/-- If two generators agree through all powers below the cutoff on a unit
vector, the difference of their time evolutions on that vector is bounded by
twice the factorial tail for a common spectral-norm bound. -/
theorem evolution_sub_norm_le_exp_tail_of_pow_agreement
    (K L : E →L[ℂ] E) (ψ : E) (hψ : ‖ψ‖ = 1) (t : ℝ)
    {Λ : ℝ} (hK : ‖K‖ ≤ Λ) (hL : ‖L‖ ≤ Λ) (b : ℕ)
    (hmatch : ∀ j < b, (K ^ j) ψ = (L ^ j) ψ) :
    ‖NormedSpace.exp ((-(t : ℂ) * Complex.I) • K) ψ -
      NormedSpace.exp ((-(t : ℂ) * Complex.I) • L) ψ‖ ≤ 2 * expTail b (Λ * |t|) := by
  let A := (-(t : ℂ) * Complex.I) • K
  let B := (-(t : ℂ) * Complex.I) • L
  have hlo : expPolynomial A b ψ = expPolynomial B b ψ := by
    simp only [expPolynomial, sum_apply]
    exact Finset.sum_congr rfl fun j hj => by
      rw [show A ^ j = (-(t : ℂ) * Complex.I) ^ j • K ^ j by exact smul_pow ..,
        show B ^ j = (-(t : ℂ) * Complex.I) ^ j • L ^ j by exact smul_pow ..]
      simp only [smul_apply, hmatch j (Finset.mem_range.mp hj)]
  have htail (M : E →L[ℂ] E) (hM : ‖M‖ ≤ Λ * |t|) :
      ‖(NormedSpace.exp M - expPolynomial M b) ψ‖ ≤ expTail b (Λ * |t|) := by
    calc
      _ ≤ ‖NormedSpace.exp M - expPolynomial M b‖ := by
        simpa [hψ] using (NormedSpace.exp M - expPolynomial M b).le_opNorm ψ
      _ ≤ _ := norm_exp_sub_polynomial_le M hM b
  change ‖NormedSpace.exp A ψ - NormedSpace.exp B ψ‖ ≤ _
  calc
    _ = ‖(NormedSpace.exp A - expPolynomial A b) ψ -
        (NormedSpace.exp B - expPolynomial B b) ψ‖ := by
      simp only [sub_apply, hlo, sub_sub_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (by
      linarith [htail A (norm_time_smul_le K t hK), htail B (norm_time_smul_le L t hL)])

end Qatlib.Papers.CircDepthShen26.DepthLowerBound
