/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor bounds for log determinants

For a positive Hermitian spectrum in `[β, 1]`, truncating the trace series of the
log determinant gives a one-sided estimate with relative error at most
`(1 - β)^m`. This is the Taylor expansion and truncation step in
[LuongoShao2020], Appendix B.2, Lemmas 36–37
([original preprint](https://arxiv.org/abs/2011.06475v1)).
-/

@[expose] public noncomputable section

namespace Qatlib.Papers.QSpectralSums20

open scoped BigOperators Matrix

/-- The coefficient-indexed terms of the series of `-log (1 - x)`. -/
def logSeriesTerm (x : ℝ) (k : ℕ) : ℝ := x ^ (k + 1) / ((k : ℝ) + 1)

/-- The degree-`m` Taylor approximation to the logarithm about one. -/
def taylorLog (m : ℕ) (a : ℝ) : ℝ :=
  -(∑ k ∈ Finset.range m, logSeriesTerm (1 - a) k)

/-- Every shifted term is at most `x^m` times the corresponding original term. -/
private theorem logSeriesTerm_shift (m k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    logSeriesTerm x (k + m) ≤ x ^ m * logSeriesTerm x k := by
  unfold logSeriesTerm
  rw [show k + m + 1 = m + (k + 1) by omega, pow_add, ← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The Taylor polynomial overestimates the logarithm on `(0, 1]`, with a relative
tail factor `(1 - a)^m`, including the zero-log endpoint. -/
theorem taylorLog_tail (m : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ taylorLog m a - Real.log a ∧
      taylorLog m a - Real.log a ≤ (1 - a) ^ m * (-Real.log a) := by
  let x := 1 - a
  have hx : 0 ≤ x := sub_nonneg.mpr ha'
  have hx' : |x| < 1 := by
    rw [abs_of_nonneg hx]
    dsimp [x]
    linarith
  have hsum : HasSum (logSeriesTerm x) (-Real.log a) := by
    have he : 1 - x = a := by dsimp [x]; ring
    change HasSum (fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log a)
    simpa only [he] using Real.hasSum_pow_div_log_of_abs_lt_one hx'
  have hshift : Summable fun k => logSeriesTerm x (k + m) :=
    (summable_nat_add_iff m).2 hsum.summable
  have htail : (∑' k, logSeriesTerm x (k + m)) = taylorLog m a - Real.log a := by
    have h := hsum.summable.sum_add_tsum_nat_add m
    rw [hsum.tsum_eq] at h
    change (∑' k, logSeriesTerm x (k + m)) = -(∑ k ∈ Finset.range m, logSeriesTerm x k) - Real.log a
    linarith only [h]
  rw [← htail]
  refine ⟨tsum_nonneg (fun k => by unfold logSeriesTerm; positivity), ?_⟩
  calc
    _ ≤ ∑' k, x ^ m * logSeriesTerm x k :=
      hshift.tsum_le_tsum (fun k => logSeriesTerm_shift m k hx) (hsum.summable.mul_left _)
    _ = _ := by rw [tsum_mul_left, hsum.tsum_eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real log determinant of a positive Hermitian matrix. -/
def logDet (A : Matrix ι ι ℂ) : ℝ := Real.log A.det.re

/-- The determinant product formula turns the log determinant into a spectral sum. -/
theorem logDet_eq_sum_log (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) :
    logDet A = ∑ i, Real.log (hA.eigenvalues i) := by
  rw [logDet, hA.det_eq_prod_eigenvalues]
  change Real.log (∏ i, (hA.eigenvalues i : ℂ)).re = _
  rw [← Complex.ofReal_prod (s := Finset.univ) hA.eigenvalues, Complex.ofReal_re]
  exact Real.log_prod (fun i _ => (hpos i).ne')

/-- Powers of the complement have trace equal to the corresponding eigenvalue power sum. -/
theorem trace_complement_pow (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (k : ℕ) :
    ((1 - A) ^ k).trace.re = ∑ i, (1 - hA.eigenvalues i) ^ k := by
  let U := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((1 - hA.eigenvalues i : ℝ) : ℂ))
  have hd : 1 - Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) = D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sub_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp [D]
    · simp [D, h]
  have hcomp : 1 - A = U D := by
    rw [← hd, map_sub, map_one, ← hA.spectral_theorem]
  rw [hcomp, ← map_pow]
  dsimp only [U]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  simp only [D, Matrix.diagonal_pow, Pi.pow_apply, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- The finite Taylor log-determinant estimate computed from matrix powers. -/
def traceTaylor (m : ℕ) (A : Matrix ι ι ℂ) : ℝ :=
  -(∑ k ∈ Finset.range m, ((1 - A) ^ (k + 1)).trace.re / ((k : ℝ) + 1))

/-- The finite trace expression equals the sum of the scalar Taylor approximations. -/
theorem traceTaylor_eq_sum (m : ℕ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    traceTaylor m A = ∑ i, taylorLog m (hA.eigenvalues i) := by
  unfold traceTaylor taylorLog logSeriesTerm
  simp only [trace_complement_pow A hA, Finset.sum_div, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

/-- Summing nonnegative scalar tails gives a one-sided relative error estimate. -/
theorem traceTaylor_tail (m : ℕ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) {β : ℝ}
    (hβ : 0 < β) (hspec : ∀ i, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) :
    0 ≤ traceTaylor m A - logDet A ∧
      traceTaylor m A - logDet A ≤ (1 - β) ^ m * (-logDet A) := by
  have hpos (i : ι) : 0 < hA.eigenvalues i := hβ.trans_le (hspec i).1
  rw [traceTaylor_eq_sum m A hA, logDet_eq_sum_log A hA hpos,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg (fun i _ => (taylorLog_tail m (hpos i) (hspec i).2).1)
  · apply Finset.sum_le_sum
    intro i _
    apply (taylorLog_tail m (hpos i) (hspec i).2).2.trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr (hspec i).2) (sub_le_sub_left (hspec i).1 _) m)
      (neg_nonneg.mpr (Real.log_nonpos (hpos i).le (hspec i).2))

/-- The actual trace Taylor estimate satisfies a relative log-determinant error bound. -/
theorem traceTaylor_relative (m : ℕ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) {β : ℝ}
    (hβ : 0 < β) (hspec : ∀ i, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) :
    |traceTaylor m A - logDet A| ≤ (1 - β) ^ m * |logDet A| := by
  obtain ⟨hlo, hhi⟩ := traceTaylor_tail m A hA hβ hspec
  have hlog : logDet A ≤ 0 := by
    rw [logDet_eq_sum_log A hA (fun i => hβ.trans_le (hspec i).1)]
    exact Finset.sum_nonpos (fun i _ => Real.log_nonpos (hβ.le.trans (hspec i).1) (hspec i).2)
  rw [abs_of_nonneg hlo, abs_of_nonpos hlog]
  exact hhi

end Qatlib.Papers.QSpectralSums20
