/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.RawChannelWord.CptpWordBound.RawChannelWord
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent program combinations and their simulation budget

[PatelWilde2023], §§2.2–2.3 of [arXiv:2309.14453v1](https://arxiv.org/pdf/2309.14453v1).
The normalization of a program is the squared norm of its coherent vector sum.
The ordered words describe the intended jump operator, and a channel word composes
the individual time slices under an explicit one-slice error bound.
-/

@[expose] public section

namespace Qatlib.Papers.WaveMatrix23

open scoped BigOperators ENNReal Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- The ordered matrix product of one polynomial word. -/
def wordProduct {I J : Type*} [Fintype I] [DecidableEq I]
    (L : J → Matrix I I ℂ) (word : List J) : Matrix I I ℂ :=
  (word.map L).prod

/-- The jump operator formed by a finite weighted sum of ordered words. -/
noncomputable def polynomialJump {I J : Type*} [Fintype I] [DecidableEq I]
    (L : J → Matrix I I ℂ) (words : Finset (List J)) (c : List J → ℝ) : Matrix I I ℂ :=
  ∑ w ∈ words, c w • wordProduct L w

/-- The sesquilinear mixed term of the single-jump dissipator. -/
noncomputable def mixedDissipator {I : Type*} [Fintype I] (A B ρ : Matrix I I ℂ) :
    Matrix I I ℂ :=
  A * ρ * Bᴴ - (1 / 2 : ℝ) • (Bᴴ * A * ρ + ρ * (Bᴴ * A))

/-- The mixed dissipator distributes over a finite sum in the first operator. -/
private theorem mixed_sum_left {I J : Type*} [Fintype I] (s : Finset J)
    (A : J → Matrix I I ℂ) (B ρ : Matrix I I ℂ) :
    mixedDissipator (∑ j ∈ s, A j) B ρ = ∑ j ∈ s, mixedDissipator (A j) B ρ := by
  simp only [mixedDissipator, Finset.sum_mul, Finset.mul_sum, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The mixed dissipator distributes over a finite sum in the adjointed operator. -/
private theorem mixed_sum_right {I J : Type*} [Fintype I] (s : Finset J)
    (A ρ : Matrix I I ℂ) (B : J → Matrix I I ℂ) :
    mixedDissipator A (∑ j ∈ s, B j) ρ = ∑ j ∈ s, mixedDissipator A (B j) ρ := by
  simp only [mixedDissipator, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
    smul_add, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Two real coefficients multiply in each mixed term. -/
private theorem mixed_smul {I : Type*} [Fintype I] (a b : ℝ) (A B ρ : Matrix I I ℂ) :
    mixedDissipator (a • A) (b • B) ρ = (a * b) • mixedDissipator A B ρ := by
  simp only [mixedDissipator, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, smul_add, smul_smul]
  rw [mul_comm b a, mul_comm (1 / 2 : ℝ) (a * b)]

/-- A coherent polynomial jump includes all word-pair terms with the product coefficients. -/
theorem polynomial_dissipator_eq {I J : Type*} [Fintype I] [DecidableEq I]
    (L : J → Matrix I I ℂ) (words : Finset (List J)) (c : List J → ℝ) (ρ : Matrix I I ℂ) :
    mixedDissipator (polynomialJump L words c) (polynomialJump L words c) ρ =
      ∑ s ∈ words, ∑ t ∈ words,
        (c s * c t) • mixedDissipator (wordProduct L s) (wordProduct L t) ρ := by
  simp only [polynomialJump, mixed_sum_left, mixed_sum_right, mixed_smul]
  exact Finset.sum_comm

/-- The coefficient-selection vector has unit squared norm for nonnegative weights of positive sum. -/
theorem coefficient_vector_normalized {J : Type*} (s : Finset J) (c : J → ℝ)
    (hc : ∀ j ∈ s, 0 ≤ c j) (hs : 0 < ∑ j ∈ s, c j) :
    (∑ j ∈ s, Real.sqrt (c j / (∑ i ∈ s, c i)) ^ 2) = 1 := by
  calc
    _ = ∑ j ∈ s, c j / (∑ i ∈ s, c i) :=
      Finset.sum_congr rfl fun j hj => Real.sq_sqrt (div_nonneg (hc j hj) hs.le)
    _ = _ := by rw [← Finset.sum_div, div_self hs.ne']

/-- The coherent program vector before normalization, with word-specific padding already included. -/
def programVector {J E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (s : Finset J) (c : J → ℝ) (v : J → E) : E :=
  ∑ j ∈ s, c j • v j

/-- The factor c of equation (2.63), computed from the coherent vector itself. -/
noncomputable def programScale {E : Type*} [Norm E] (v : E) : ℝ :=
  ‖v‖ ^ 2

/-- A nonzero program vector is normalized by the inverse square root of its program scale. -/
theorem normalized_program_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) : ‖(Real.sqrt (programScale v))⁻¹ • v‖ = 1 := by
  rw [programScale, Real.sqrt_sq (norm_nonneg v), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The simulation uses one program copy per slice and assigns an unnormalized diamond allowance. -/
noncomputable def programWord {D : ℕ} (actual ideal : QuantumChannel D D) (C c t : ℝ) (n : ℕ) :
    List (ApproxStep D) :=
  List.replicate n ⟨actual, ideal, 2 * C * (c * t / (n : ℝ)) ^ 2⟩

/-- A uniform slice error implies the normalized diamond error for n copies. -/
theorem program_word_diamond_le {D : ℕ} (actual ideal : QuantumChannel D D)
    (C c t : ℝ) (n : ℕ) (hC : 0 ≤ C) (hn : 0 < n)
    (hlocal : finiteDiamondNorm (actual.map - ideal.map) ≤
      ENNReal.ofReal (2 * C * (c * t / (n : ℝ)) ^ 2)) :
    finiteDiamondDistance (actualWord (programWord actual ideal C c t n)).map
      (idealWord (programWord actual ideal C c t n)).map ≤
        ENNReal.ofReal (C * (c * t) ^ 2 / (n : ℝ)) := by
  have hstep : 0 ≤ 2 * C * (c * t / (n : ℝ)) ^ 2 := by positivity
  have h := (g2 D (programWord actual ideal C c t n) (by
    intro step hmem
    have hsame := List.eq_of_mem_replicate (show
      step ∈ List.replicate n ⟨actual, ideal, 2 * C * (c * t / (n : ℝ)) ^ 2⟩ from hmem)
    subst step
    exact ⟨hstep, hlocal⟩)).2.1
  have hv : budget (programWord actual ideal C c t n) / 2 = C * (c * t) ^ 2 / (n : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [budget, programWord, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    field_simp
  rwa [hv] at h

/-- The composition uses exactly n program copies. -/
theorem programWord_length {D : ℕ} (actual ideal : QuantumChannel D D)
    (C c t : ℝ) (n : ℕ) : (programWord actual ideal C c t n).length = n := by
  simp [programWord]

/-- Combining the copy factor with the preparation factor gives c to the three-halves scaling. -/
theorem preparation_work_factor (c S t ε : ℝ) (hc : 0 < c) :
    (c ^ 2 * t ^ 2 / ε) * (S / Real.sqrt c) = S * (c * Real.sqrt c) * t ^ 2 / ε := by
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos_of_pos hc).ne'
  have h : c ^ 2 / Real.sqrt c = c * Real.sqrt c := by
    apply (div_eq_iff hs).mpr
    rw [mul_assoc, Real.mul_self_sqrt hc.le, pow_two]
  calc
    _ = S * (c ^ 2 / Real.sqrt c) * t ^ 2 / ε := by ring
    _ = _ := by rw [h]

end Qatlib.Papers.WaveMatrix23
