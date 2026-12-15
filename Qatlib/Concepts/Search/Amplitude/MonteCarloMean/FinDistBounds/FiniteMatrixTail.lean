/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-deviation matrix tails for finite independent records

A quadratic bound on the scalar exponential gives an order bound on the
one-draw MGF. Golden–Thompson iterates the real trace exponential over the
product record law. Testing both signs controls the operator norm of the
Hermitian sum. The finite noise model uses one common upper bound on the
pointwise radius and the one-draw matrix second moment, and a positive
deviation at most one.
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

/-- A quadratic scalar exponential expansion valid up to absolute input three quarters. -/
theorem exp_le_quadratic_three_quarters {x : ℝ} (h : |x| ≤ 3/4) :
    Real.exp x ≤ 1 + x + (2/3) * x^2 := by
  have h' : |x| ≤ 1 := h.trans (by norm_num)
  have rem := Real.exp_bound h' (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at rem
  have hcube : |x|^3 ≤ (3/4 : ℝ) * x^2 := by
    rw [pow_succ, sq_abs, mul_comm (x^2)]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg x)
  have hub := (le_abs_self _).trans rem
  linarith

/-- The scalar estimate lifts to the Hermitian matrix order by the spectral calculus. -/
theorem exp_le_quadratic_matrix (d : ℕ) (hd : 0 < d) (Y : Operator d)
    (hY : Y.IsHermitian) (hbound : ‖Y‖ ≤ 3/4) :
    NormedSpace.exp Y ≤ 1 + Y + (2/3 : ℝ) • Y^2 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let H : HermitianMat (Fin d) ℂ := ⟨Y, hY⟩
  have hcf : H.exp ≤ 1 + H + (2/3 : ℝ) • H^2 := by
    have hf : H.cfc Real.exp ≤ H.cfc (fun y : ℝ => 1 + y + (2/3) * y^2) := by
      rw [← sub_nonneg, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
      intro i
      have hEig : |H.H.eigenvalues i| ≤ ‖Y‖ := by
        simpa only [Real.norm_eq_abs] using!
          spectrum.norm_le_norm_of_mem (hY.eigenvalues_mem_spectrum_real i)
      exact sub_nonneg.mpr (exp_le_quadratic_three_quarters (hEig.trans hbound))
    have hp : H.cfc (fun y : ℝ => 1 + y + (2/3) * y^2) =
        1 + H + (2/3 : ℝ) • H^2 := by
      rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_add_apply,
        HermitianMat.cfc_const, HermitianMat.cfc_id']
      have hpow : H.cfc (fun y : ℝ => y ^ 2) = H^2 := HermitianMat.cfc_pow H (n := 2)
      rw [HermitianMat.cfc_const_mul, hpow]
      simp
    rwa [hp] at hf
  have hmat : H.exp.mat = NormedSpace.exp Y := mmw_hermitian_exp_mat H
  have hH : H.mat = Y := rfl
  apply Matrix.le_iff.mpr
  have hh := HermitianMat.le_iff.mp hcf
  simpa only [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_pow, hmat, hH] using hh

/-- Trace of the exponential used as the noncommutative exponential moment. -/
def traceExp {d : ℕ} (A : Operator d) : ℝ := (Matrix.trace (NormedSpace.exp A)).re

/-- The matrix exponential averaged over one draw of the actual finite law. -/
def oneDrawMatrixMgf {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) (θ : ℝ) : Operator d :=
  ∑ o, p.prob o • NormedSpace.exp (θ • X o)

/-- The sum of squared matrices weighted by the actual finite record law. -/
def finiteMatrixSecond {d : ℕ} {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) : Operator d := ∑ o, p.prob o • X o ^ 2

/-- A centered family with a matrix second-moment bound gives one bounded matrix MGF. -/
theorem one_draw_matrix_mgf_le {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) (θ B : ℝ) (hX : ∀ o, (X o).IsHermitian)
    (hrange : ∀ o, ‖θ • X o‖ ≤ 3/4)
    (hmean : ∑ o, p.prob o • X o = 0)
    (hvariance : finiteMatrixSecond p X ≤ B • (1 : Operator d)) :
    oneDrawMatrixMgf p X θ ≤ Real.exp ((2/3) * θ^2 * B) • (1 : Operator d) := by
  have hweight : ∀ o, NormedSpace.exp (θ • X o) ≤
      1 + θ • X o + ((2/3 : ℝ) * θ^2) • X o ^ 2 := by
    intro o
    have h := exp_le_quadratic_matrix d hd _ ((hX o).smul (by simp [IsSelfAdjoint])) (hrange o)
    rw [show (θ • X o)^2 = θ^2 • X o^2 by
      rw [pow_two, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]]
      at h
    simpa only [smul_smul] using h
  have hconst : (∑ o, p.prob o • (1 : Operator d)) = 1 := by
    rw [← Finset.sum_smul, p.sum_one, one_smul]
  have pull (c : ℝ) (Y : Ω → Operator d) :
      (∑ o, p.prob o • (c • Y o)) = c • ∑ o, p.prob o • Y o := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [smul_comm]
  let g := (2/3 : ℝ) * θ^2
  have hg : 0 ≤ g := by dsimp [g]; positivity
  calc
    oneDrawMatrixMgf p X θ ≤ ∑ o, p.prob o • (1 + θ • X o + g • X o^2) :=
      Finset.sum_le_sum (fun o _ => smul_le_smul_of_nonneg_left (hweight o) (p.nonneg o))
    _ = 1 + g • finiteMatrixSecond p X := by
      simp only [smul_add, Finset.sum_add_distrib, pull, hconst, hmean, smul_zero,
        add_zero, finiteMatrixSecond]
    _ ≤ (1 + g*B) • (1 : Operator d) := by
      have hv := smul_le_smul_of_nonneg_left hvariance hg
      rw [smul_smul] at hv
      rw [add_smul, one_smul]
      exact add_le_add (le_refl (1 : Operator d)) hv
    _ ≤ Real.exp (g*B) • (1 : Operator d) := by
      apply smul_le_smul_of_nonneg_right _ (show (0 : Operator d) ≤ 1 from zero_le_one)
      rw [add_comm]
      exact Real.add_one_le_exp _

/-- Independence and Golden–Thompson bound the trace exponential after one more draw. -/
private theorem one_draw_trace_step {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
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

/-- The finite product law gives a trace exponential bounded by dimension times
the one-draw scalar MGF upper bound raised to the number of independent draws. -/
theorem finite_independent_trace_exp_le {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian) (θ C : ℝ) (hC : 0 ≤ C)
    (hMgf : oneDrawMatrixMgf p X θ ≤ C • (1 : Operator d)) (T : ℕ) :
    (∑ tape : Fin T → Ω, p.probOf tape * traceExp (θ • ∑ t, X (tape t))) ≤ (d : ℝ) * C^T := by
  induction T with
  | zero =>
    simp [traceExp, FinDist.probOf, Matrix.trace_one]
  | succ T ih =>
    let E := Fin.consEquiv (fun _ : Fin (T+1) => Ω)
    rw [← E.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have split (o : Ω) (z : Fin T → Ω) :
        p.probOf (E (o,z)) * traceExp (θ • ∑ t, X (E (o,z) t)) =
          p.probOf z * (p.prob o * traceExp ((θ • ∑ t, X (z t)) + θ • X o)) := by
      rw [FinDist.probOf, Fin.prod_univ_succ, Fin.sum_univ_succ]
      change (p.prob o * p.probOf z) * traceExp (θ • (X o + ∑ t, X (z t))) = _
      rw [smul_add, add_comm (θ • X o)]
      ring
    simp_rw [split, ← Finset.mul_sum]
    calc
      _ ≤ ∑ z : Fin T → Ω, p.probOf z * (C * traceExp (θ • ∑ t, X (z t))) := by
        apply Finset.sum_le_sum
        intro z _
        have hS : (∑ t : Fin T, X (z t)).IsHermitian :=
          isSelfAdjoint_sum _ fun t _ => hX (z t)
        exact mul_le_mul_of_nonneg_left
          (one_draw_trace_step hd p X hX θ C hMgf _ (hS.smul (by simp [IsSelfAdjoint])))
          (Finset.prod_nonneg fun t _ => p.nonneg (z t))
      _ = C * ∑ z : Fin T → Ω, p.probOf z * traceExp (θ • ∑ t, X (z t)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ C * ((d : ℝ) * C^T) := mul_le_mul_of_nonneg_left ih hC
      _ = _ := by rw [pow_succ]; ring

/-- The real trace exponential of a scaled Hermitian matrix is the sum
of scalar exponentials of its scaled spectral values. -/
private theorem trace_exp_eigenvalues {d : ℕ} (A : Operator d) (hA : A.IsHermitian) (θ : ℝ) :
    traceExp (θ • A) = ∑ j, Real.exp (θ * hA.eigenvalues j) := by
  let H : HermitianMat (Fin d) ℂ := ⟨A, hA⟩
  have hh : H.cfc (fun x => Real.exp (θ*x)) = (θ • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := θ), ← HermitianMat.cfc_comp_apply]
  have hm := H.trace_cfc_eq (fun x => Real.exp (θ*x))
  rw [hh, HermitianMat.trace_eq_re_trace, mmw_hermitian_exp_mat, HermitianMat.mat_smul] at hm
  exact hm

/-- If the operator norm is at least the positive target, one of the two
signed trace exponentials is at least the corresponding scalar exponential. -/
private theorem exp_threshold_of_norm_le {d : ℕ} (A : Operator d) (hA : A.IsHermitian)
    (θ b : ℝ) (hθ : 0 ≤ θ) (hb : 0 < b) (h : b ≤ ‖A‖) :
    Real.exp (θ*b) ≤ traceExp (θ • A) + traceExp ((-θ) • A) := by
  have hn : ‖A‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  have hlarge : ∃ i, b ≤ |hA.eigenvalues i| := by
    by_contra! hs
    apply not_lt_of_ge h
    rw [hn]
    exact (pi_norm_lt_iff hb).mpr fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs i
  obtain ⟨i, hi⟩ := hlarge
  rw [trace_exp_eigenvalues A hA θ, trace_exp_eigenvalues A hA (-θ)]
  rcases le_abs.mp hi with hright | hleft
  · have term : Real.exp (θ*b) ≤ Real.exp (θ * hA.eigenvalues i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hright hθ)
    have hp : Real.exp (θ * hA.eigenvalues i) ≤ ∑ j, Real.exp (θ * hA.eigenvalues j) :=
      Finset.single_le_sum (f := fun j : Fin d => Real.exp (θ * hA.eigenvalues j))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hnon : 0 ≤ ∑ j, Real.exp (-θ * hA.eigenvalues j) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact (term.trans hp).trans (le_add_of_nonneg_right hnon)
  · have term : Real.exp (θ*b) ≤ Real.exp ((-θ) * hA.eigenvalues i) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hleft hθ]
    have hp : Real.exp (-θ * hA.eigenvalues i) ≤ ∑ j, Real.exp (-θ * hA.eigenvalues j) :=
      Finset.single_le_sum (f := fun j : Fin d => Real.exp (-θ * hA.eigenvalues j))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hnon : 0 ≤ ∑ j, Real.exp (θ * hA.eigenvalues j) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact (term.trans hp).trans (le_add_of_nonneg_left hnon)

/-- Two-sided finite trace Markov step, including the threshold-equality case. -/
private theorem finite_trace_markov {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian) (T : ℕ)
    (θ b : ℝ) (hθ : 0 ≤ θ) (hb : 0 < b) :
    p.probEvent (fun z : Fin T → Ω => b ≤ ‖∑ t, X (z t)‖) * Real.exp (θ*b) ≤
      (∑ z : Fin T → Ω, p.probOf z * traceExp (θ • ∑ t, X (z t))) +
      (∑ z : Fin T → Ω, p.probOf z * traceExp ((-θ) • ∑ t, X (z t))) := by
  rw [FinDist.probEvent, Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  let S : Operator d := ∑ t : Fin T, X (z t)
  have hn : 0 ≤ p.probOf z := Finset.prod_nonneg fun t _ => p.nonneg (z t)
  have hs : S.IsHermitian := isSelfAdjoint_sum _ fun t _ => hX (z t)
  have hpos (s : ℝ) : 0 ≤ traceExp (s • S) :=
    (mmw_exp_positive_trace d _ hd (hs.smul (by simp [IsSelfAdjoint]))).2.1.le
  by_cases h : b ≤ ‖S‖
  · change (if b ≤ ‖S‖ then p.probOf z else 0) * Real.exp (θ*b) ≤ _
    rw [ite_eq_left h, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_threshold_of_norm_le S hs θ b hθ hb h) hn
  · change (if b ≤ ‖S‖ then p.probOf z else 0) * Real.exp (θ*b) ≤ _
    rw [ite_eq_right h, zero_mul]
    exact add_nonneg (mul_nonneg hn (hpos θ)) (mul_nonneg hn (hpos (-θ)))

/-- The simplified Bernstein tail for a finite iid Hermitian law, with the exact
small-deviation constant from the source. The radius is bounded by the variance
upper bound parameter. -/
theorem finite_iid_matrix_small_tail {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian)
    (B : ℝ) (hB : 0 < B) (hR : ∀ o, ‖X o‖ ≤ B)
    (hmean : ∑ o, p.prob o • X o = 0) (hvar : finiteMatrixSecond p X ≤ B • (1 : Operator d))
    (T : ℕ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    p.probEvent (fun z : Fin T → Ω => (T : ℝ)*ε ≤ ‖∑ t, X (z t)‖) ≤
      2 * (d : ℝ) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8*B))) := by
  let θ : ℝ := 3 * ε / (4 * B)
  let C : ℝ := Real.exp ((2/3) * θ^2 * B)
  let b : ℝ := (T : ℝ)*ε
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hθB : θ * B ≤ 3/4 := by
    calc
      _ = 3*ε/4 := by dsimp [θ]; field_simp
      _ ≤ _ := by linarith
  have hp (o : Ω) : ‖θ • X o‖ ≤ 3/4 := by
    rw [norm_smul, Real.norm_of_nonneg hθ]
    exact (mul_le_mul_of_nonneg_left (hR o) hθ).trans hθB
  have hm := one_draw_matrix_mgf_le hd p X θ B hX hp hmean hvar
  have hmn := one_draw_matrix_mgf_le hd p X (-θ) B hX
    (fun o => by simpa only [neg_smul, norm_neg] using hp o) hmean hvar
  rw [neg_sq] at hmn
  have hpos := finite_independent_trace_exp_le hd p X hX θ C (by exact (Real.exp_pos _).le) hm T
  have hneg := finite_independent_trace_exp_le hd p X hX (-θ) C (by exact (Real.exp_pos _).le) hmn T
  have hmark := finite_trace_markov hd p X hX T θ b hθ hb
  have hall := hmark.trans (add_le_add hpos hneg)
  calc
    _ ≤ ((d : ℝ)*C^T + (d : ℝ)*C^T) / Real.exp (θ*b) :=
      (le_div_iff₀ (Real.exp_pos (θ*b))).2 hall
    _ = 2 * (d : ℝ) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8*B))) := by
      rw [show (d : ℝ)*C^T + (d : ℝ)*C^T = 2*(d : ℝ)*C^T by ring, mul_div_assoc]
      congr 1
      dsimp only [C]
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      dsimp only [θ, b]
      field_simp
      norm_num

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
