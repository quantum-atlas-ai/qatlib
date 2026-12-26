/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator

/-!
# Trace exponential bounds for one finite draw

For an arbitrary Hermitian current value, a finite conditional law and an
upper bound on its matrix moment generating function give a trace estimate
via Golden–Thompson. Spectral symmetry allows a single signed exponential
to detect the operator norm, with no extra factor of two.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Matrix
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

/-- Trace of the exponential used as the noncommutative exponential moment. -/
def traceExp {d : ℕ} (A : Operator d) : ℝ := (Matrix.trace (NormedSpace.exp A)).re

/-- The matrix exponential averaged over one draw of the actual finite law. -/
def oneDrawMatrixMgf {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) (θ : ℝ) : Operator d :=
  ∑ o, p.prob o • NormedSpace.exp (θ • X o)

/-- Golden–Thompson bounds the trace exponential after one draw at any fixed history. -/
theorem one_draw_trace_step {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian) (θ C : ℝ)
    (hMgf : oneDrawMatrixMgf p X θ ≤ C • (1 : Operator d))
    (A : Operator d) (hA : A.IsHermitian) :
    (∑ o, p.prob o * traceExp (A + θ • X o)) ≤ C * traceExp A := by
  have hpos := (mmw_exp_positive_trace d A hd hA).1
  have htrace := mmw_trace_mul_mono d (NormedSpace.exp A) _ _ hpos hMgf
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul] at htrace
  simp only [Complex.smul_re, smul_eq_mul] at htrace
  change (NormedSpace.exp A * oneDrawMatrixMgf p X θ).trace.re ≤ C * traceExp A at htrace
  calc
    _ ≤ ∑ o, p.prob o * (NormedSpace.exp A * NormedSpace.exp (θ • X o)).trace.re :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
        (matrix_mw_golden_thompson_trace_potential d A (θ • X o) hA
          ((hX o).smul (by simp [IsSelfAdjoint]))) (p.nonneg o)
    _ = (NormedSpace.exp A * oneDrawMatrixMgf p X θ).trace.re := by
      simp only [oneDrawMatrixMgf, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
    _ ≤ _ := htrace

/-- The real trace exponential of a scaled Hermitian matrix is the sum
of scalar exponentials of its scaled spectral values. -/
theorem trace_exp_eigenvalues {d : ℕ} (A : Operator d) (hA : A.IsHermitian) (θ : ℝ) :
    traceExp (θ • A) = ∑ j, Real.exp (θ * hA.eigenvalues j) := by
  let H : HermitianMat (Fin d) ℂ := ⟨A, hA⟩
  have hh : H.cfc (fun x => Real.exp (θ*x)) = (θ • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := θ), ← HermitianMat.cfc_comp_apply]
  have hm := H.trace_cfc_eq (fun x => Real.exp (θ*x))
  rw [hh, HermitianMat.trace_eq_re_trace, mmw_hermitian_exp_mat, HermitianMat.mat_smul] at hm
  exact hm

/-- A Hermitian matrix whose norm reaches a positive threshold has an eigenvalue
whose absolute value reaches that threshold. -/
theorem exists_abs_eigenvalue_ge {d : ℕ} (A : Operator d) (hA : A.IsHermitian)
    {b : ℝ} (hb : 0 < b) (h : b ≤ ‖A‖) : ∃ i, b ≤ |hA.eigenvalues i| := by
  have hn : ‖A‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  by_contra! hs
  apply not_lt_of_ge h
  rw [hn]
  exact (pi_norm_lt_iff hb).mpr fun i => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hs i

/-- A single positive exponential detects a norm threshold when the real
spectrum is invariant under negation, as for Hermitian dilations. -/
theorem trace_exp_threshold_symmetric {d : ℕ} (A : Operator d) (hA : A.IsHermitian)
    (hs : spectrum ℝ (-A) = spectrum ℝ A)
    {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b) (h : b ≤ ‖A‖) :
    Real.exp (θ*b) ≤ traceExp (θ • A) := by
  obtain ⟨i,hi⟩ := exists_abs_eigenvalue_ge A hA hb h
  have hh : ∃ j, b ≤ hA.eigenvalues j := by
    rcases le_abs.mp hi with hp|hn
    · exact ⟨i,hp⟩
    have he : -hA.eigenvalues i ∈ spectrum ℝ A := by
      rw [← hs, ← spectrum.neg_eq, Set.mem_neg, neg_neg]
      exact hA.eigenvalues_mem_spectrum_real i
    rw [hA.spectrum_real_eq_range_eigenvalues] at he
    obtain ⟨j,hj⟩ := he
    exact ⟨j,by rw [hj]; exact hn⟩
  obtain ⟨j,hj⟩ := hh
  rw [trace_exp_eigenvalues A hA θ]
  exact (Real.exp_monotone (mul_le_mul_of_nonneg_left hj hθ)).trans
    (Finset.single_le_sum (f := fun k => Real.exp (θ * hA.eigenvalues k))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j))

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
