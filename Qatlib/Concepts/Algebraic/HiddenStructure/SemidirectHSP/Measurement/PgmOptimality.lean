/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.Measurement.PgmSupport
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.Measurement.PgmSpectrum

/-!
# Spectral existence and sufficient measurement optimality

Obtains spectral data for a positive semidefinite matrix and proves the trace
inequalities used in a sufficient Yuen–Kennedy–Lax optimality condition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Matrix
open scoped ComplexOrder

namespace Qatlib.Concepts.SemidirectHSP.PgmOptimality

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive semidefinite matrix has spectral data with nonnegative eigenvalues. -/
theorem specData_exists {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    Nonempty (Qatlib.Concepts.SemidirectHSP.PgmSpectrum.SpecData S) := by
  classical
  have hh : S.IsHermitian := hS.1
  refine ⟨(hh.eigenvectorUnitary : Matrix n n ℂ), hh.eigenvalues, ?_, ?_, ?_⟩
  · -- `Uᴴ * U = 1`
    have h := Unitary.coe_star_mul_self hh.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  · -- `d ≥ 0`
    intro i
    exact hS.eigenvalues_nonneg i
  · -- `S = U · diag d · Uᴴ`
    conv_lhs => rw [hh.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    simp only [RCLike.ofReal]
    rfl

/-- Choose spectral data for a positive semidefinite matrix. -/
def specDataOf {S : Matrix n n ℂ} (hS : S.PosSemidef) : Qatlib.Concepts.SemidirectHSP.PgmSpectrum.SpecData S :=
  Classical.choice (specData_exists hS)

/-- Every positive semidefinite matrix admits an inverse square root on its support. -/
theorem pgmRoot_exists {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    Nonempty (Qatlib.Concepts.SemidirectHSP.PgmSupport.PGMRoot S) :=
  ⟨Qatlib.Concepts.SemidirectHSP.PgmSpectrum.toPGMRoot (specDataOf hS)⟩

/-- Choose an inverse square root on the support of a positive semidefinite matrix. -/
def pgmRootOf {S : Matrix n n ℂ} (hS : S.PosSemidef) : Qatlib.Concepts.SemidirectHSP.PgmSupport.PGMRoot S :=
  Qatlib.Concepts.SemidirectHSP.PgmSpectrum.toPGMRoot (specDataOf hS)

/-- A Hermitian matrix is unitarily conjugate to the diagonal of its real eigenvalues. -/
theorem isHermitian_eq_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧
      A = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  classical
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues, ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    simp only [RCLike.ofReal]
    rfl

/-- The real part of the trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_re_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  classical
  have hh : A.IsHermitian := hA.1
  set U : Matrix n n ℂ := (hh.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hspec : A = U * diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : A = (hh.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) *
        (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hh.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      simp only [RCLike.ofReal]
      rfl
    conv_lhs => rw [h1]

  have hC : (Uᴴ * B * U).PosSemidef := by
    simpa using hB.mul_mul_conjTranspose_same Uᴴ

  have htr : (A * B).trace
      = (diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace := by
    conv_lhs => rw [hspec]
    rw [show U * diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * Uᴴ * B
          = U * (diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B)) from by
        noncomm_ring]
    rw [Matrix.trace_mul_comm]
    rw [show diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B) * U
          = diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U) from by
        noncomm_ring]

  have hdiag : (diagonal (fun i => ((hh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U)).trace
      = ∑ i, ((hh.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr, hdiag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hd : 0 ≤ hh.eigenvalues i := hA.eigenvalues_nonneg i
  have hCii : 0 ≤ ((Uᴴ * B * U) i i).re := by
    have h := hC.diag_nonneg (i := i)
    exact (RCLike.nonneg_iff.mp h).1
  have hmul : 0 ≤ hh.eigenvalues i * ((Uᴴ * B * U) i i).re := mul_nonneg hd hCii
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hmul

/-- A positive semidefinite test matrix preserves the trace order of two matrices. -/
theorem trace_mul_le_of_sub_posSemidef {A P Q : Matrix n n ℂ} (hA : A.PosSemidef)
    (h : (Q - P).PosSemidef) :
    ((A * P).trace).re ≤ ((A * Q).trace).re := by
  have h0 : 0 ≤ ((A * (Q - P)).trace).re := trace_mul_re_nonneg hA h
  have hsplit : A * Q = A * P + A * (Q - P) := by
    rw [Matrix.mul_sub]
    abel
  rw [hsplit, Matrix.trace_add, Complex.add_re]
  linarith

omit [DecidableEq n] in
/-- The real part of a two-factor trace is invariant under swapping the factors. -/
theorem trace_mul_comm_re (A B : Matrix n n ℂ) :
    ((A * B).trace).re = ((B * A).trace).re := by
  rw [Matrix.trace_mul_comm]

/-- A feasible dual upper bound that is attained certifies optimality. -/
theorem ykl_sufficiency {ι : Type*} [Fintype ι] [Nonempty ι]
    (ρ E : ι → Matrix n n ℂ)
    (hρ : ∀ d, (ρ d).PosSemidef) (_hE : ∀ d, (E d).PosSemidef)
    (hykl : ∀ j, (∑ d, ρ d * E d - ρ j).PosSemidef) :
    ∀ N : ι → Matrix n n ℂ, (∀ d, (N d).PosSemidef) →
      (1 - ∑ d, N d).PosSemidef →
      ∑ d, ((N d * ρ d).trace).re ≤ ∑ d, ((E d * ρ d).trace).re := by
  classical
  intro N hN hNsum
  set Y : Matrix n n ℂ := ∑ d, ρ d * E d with hY

  have hYpsd : Y.PosSemidef := by
    obtain ⟨j₀⟩ := (inferInstance : Nonempty ι)
    have h1 : (ρ j₀).PosSemidef := hρ j₀
    have h2 : (Y - ρ j₀).PosSemidef := by
      rw [hY]
      exact hykl j₀
    have h3 : Y = ρ j₀ + (Y - ρ j₀) := by abel
    rw [h3]
    exact h1.add h2

  have hstep : ∀ j, ((N j * ρ j).trace).re ≤ ((N j * Y).trace).re := by
    intro j
    have hsub : (Y - ρ j).PosSemidef := by
      rw [hY]
      exact hykl j
    exact trace_mul_le_of_sub_posSemidef (hN j) hsub

  have hsum : ∑ j, ((N j * Y).trace).re = (((∑ j, N j) * Y).trace).re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

  have hlast : (((∑ j, N j) * Y).trace).re ≤ (Y.trace).re := by
    have hcomp : 0 ≤ (((1 : Matrix n n ℂ) - ∑ j, N j) * Y).trace.re :=
      trace_mul_re_nonneg hNsum hYpsd
    have hsplit : (∑ j, N j) * Y = Y - ((1 : Matrix n n ℂ) - ∑ j, N j) * Y := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [hsplit, Matrix.trace_sub, Complex.sub_re]
    linarith

  have hYtr : (Y.trace).re = ∑ j, ((E j * ρ j).trace).re := by
    rw [hY, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => (trace_mul_comm_re (ρ j) (E j))
  calc ∑ d, ((N d * ρ d).trace).re
      ≤ ∑ d, ((N d * Y).trace).re := Finset.sum_le_sum fun j _ => hstep j
    _ = (((∑ d, N d) * Y).trace).re := hsum
    _ ≤ (Y.trace).re := hlast
    _ = ∑ d, ((E d * ρ d).trace).re := hYtr

section CountingBound

/-- A nonnegative count that is zero or at least one dominates its own square root. -/
theorem sqrt_le_self_of {x : ℝ} (hx : 0 ≤ x) (h : x = 0 ∨ 1 ≤ x) :
    Real.sqrt x ≤ x := by
  rcases h with h0 | h1
  · rw [h0, Real.sqrt_zero]
  · have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    nlinarith [Real.sqrt_nonneg x]

/-- Cauchy–Schwarz bounds the squared sum of square roots by the cardinality times the mass. -/
theorem sqrt_sum_sq_le_card_mul {S : Type*} [Fintype S] (η : S → ℝ)
    (hη : ∀ s, 0 ≤ η s) :
    (∑ s, Real.sqrt (η s)) ^ 2 ≤ (Fintype.card S : ℝ) * ∑ s, η s := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun s => Real.sqrt (η s)) (g := fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hsq : ∀ s, Real.sqrt (η s) ^ 2 = η s := fun s => Real.sq_sqrt (hη s)
  simpa only [hsq, mul_comm] using h

/-- For counts that are zero or at least one, the squared root sum is bounded by the squared mass. -/
theorem sqrt_sum_sq_le_sq_sum {S : Type*} [Fintype S] (η : S → ℝ)
    (hη : ∀ s, 0 ≤ η s) (hint : ∀ s, η s = 0 ∨ 1 ≤ η s) :
    (∑ s, Real.sqrt (η s)) ^ 2 ≤ (∑ s, η s) ^ 2 := by
  have hle : ∑ s, Real.sqrt (η s) ≤ ∑ s, η s :=
    Finset.sum_le_sum fun s _ => sqrt_le_self_of (hη s) (hint s)
  have h0 : 0 ≤ ∑ s, Real.sqrt (η s) :=
    Finset.sum_nonneg fun s _ => Real.sqrt_nonneg _
  nlinarith

/-- Bound the squared sum of square roots using the smaller of the mass and the cardinality. -/
theorem fiber_cauchy_bound {S : Type*} [Fintype S] (η : S → ℝ) (hη : ∀ s, 0 ≤ η s)
    {m : ℝ} (hsum : ∑ s, η s = m) (hint : ∀ s, η s = 0 ∨ 1 ≤ η s) :
    (∑ s, Real.sqrt (η s)) ^ 2 ≤ min m (Fintype.card S : ℝ) * m := by
  have h1 : (∑ s, Real.sqrt (η s)) ^ 2 ≤ (Fintype.card S : ℝ) * m := by
    have h := sqrt_sum_sq_le_card_mul η hη
    rwa [hsum] at h
  have h2 : (∑ s, Real.sqrt (η s)) ^ 2 ≤ m ^ 2 := by
    have h := sqrt_sum_sq_le_sq_sum η hη hint
    rwa [hsum] at h
  have hm : 0 ≤ m := hsum ▸ Finset.sum_nonneg fun s _ => hη s
  have hc : (0 : ℝ) ≤ (Fintype.card S : ℝ) := by positivity
  rcases le_total m (Fintype.card S : ℝ) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- Sum the pointwise upper bounds and normalize to obtain the minimum divided by the cardinality. -/
theorem normalized_sum_le_min_div {X : Type*} [Fintype X] {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m)
    (F : X → ℝ) (hF : ∀ x, F x ≤ min m Q * m)
    (hcard : (Fintype.card X : ℝ) = Q) (P : ℝ)
    (hP : P = (Q ^ 2 * m)⁻¹ * ∑ x, F x) :
    P ≤ min m Q / Q := by
  have hsum : ∑ x, F x ≤ Q * (min m Q * m) := by
    calc ∑ x, F x ≤ ∑ _x : X, min m Q * m := Finset.sum_le_sum fun x _ => hF x
      _ = (Fintype.card X : ℝ) * (min m Q * m) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Q * (min m Q * m) := by rw [hcard]
  calc P = (Q ^ 2 * m)⁻¹ * ∑ x, F x := hP
    _ ≤ (Q ^ 2 * m)⁻¹ * (Q * (min m Q * m)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = min m Q / Q := by
        field_simp

/-- The normalized square-root fiber sum is bounded by the counting minimum. -/
theorem fiber_success_le_min_div {X S : Type*} [Fintype X] [Fintype S]
    (η : X → S → ℝ) (hη : ∀ x s, 0 ≤ η x s) {m Q : ℝ} (hm : 0 < m) (hQ : 0 < Q)
    (hrow : ∀ x, ∑ s, η x s = m) (hint : ∀ x s, η x s = 0 ∨ 1 ≤ η x s)
    (hcard : (Fintype.card X : ℝ) = Q) (hcardS : (Fintype.card S : ℝ) = Q) (P : ℝ)
    (hP : P = (Q ^ 2 * m)⁻¹ * ∑ x, (∑ s, Real.sqrt (η x s)) ^ 2) :
    P ≤ min m Q / Q := by
  refine normalized_sum_le_min_div hQ hm (fun x => (∑ s, Real.sqrt (η x s)) ^ 2) (fun x => ?_)
    hcard P hP
  have h := fiber_cauchy_bound (η x) (hη x) (hrow x) (hint x)
  rwa [hcardS] at h

end CountingBound

end

end Qatlib.Concepts.SemidirectHSP.PgmOptimality
