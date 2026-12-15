/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Entire power series of finite matrices

Coefficient data with absolute convergence at every radius define a
matrix function by an infinite sum in Euclidean operator norm. The
series is analytic at every matrix, agrees with the corresponding
scalar series on eigenvectors, and admits a majorant on any operator
or spectral disk. The nonempty dimension requirement in the spectral
norm comparison is the usual unital operator norm convention.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.MatrixContour.EntireSeries

open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- Taylor coefficients whose absolute series converges at every
nonnegative radius. -/
structure EntireCoefficients where
  coeff : ℕ → ℂ
  summable_norm_mul_pow : ∀ r : ℝ, 0 ≤ r → Summable (fun n => ‖coeff n‖ * r ^ n)

/-- Evaluation of the associated scalar entire function. -/
def EntireCoefficients.scalarValue (f : EntireCoefficients) (z : ℂ) : ℂ :=
  ∑' n, f.coeff n * z ^ n

/-- Evaluation by the full infinite power series of the matrix. -/
def EntireCoefficients.matrixValue {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : EntireCoefficients) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑' n, f.coeff n • A ^ n

/-- The positive scalar majorant of an entire series at a radius. -/
def EntireCoefficients.majorant (f : EntireCoefficients) (r : ℝ) : ℝ :=
  ∑' n, ‖f.coeff n‖ * r ^ n

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The power bound continues to hold in the empty dimension. -/
private theorem matrix_norm_pow_le (A : Matrix ι ι ℂ) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let _ := h
    have hz : A ^ n = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    positivity
  | inr h =>
    let _ := h
    exact norm_pow_le _ _

/-- The operator series converges absolutely at every finite matrix. -/
theorem summable_matrix_series_norm (f : EntireCoefficients) (A : Matrix ι ι ℂ) :
    Summable (fun n => ‖f.coeff n • A ^ n‖) := by
  apply (f.summable_norm_mul_pow ‖A‖ (norm_nonneg _)).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
  exact mul_le_mul_of_nonneg_left (matrix_norm_pow_le A n) (norm_nonneg _)

/-- The actual matrix power-series evaluation is given by a convergent sum. -/
theorem hasSum_matrix_series (f : EntireCoefficients) (A : Matrix ι ι ℂ) :
    HasSum (fun n => f.coeff n • A ^ n) (f.matrixValue A) :=
  (summable_matrix_series_norm f A).of_norm.hasSum

/-- The scalar power-series evaluation also has an absolutely convergent sum. -/
theorem hasSum_scalar_series (f : EntireCoefficients) (z : ℂ) :
    HasSum (fun n => f.coeff n * z ^ n) (f.scalarValue z) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_mul, norm_pow] using f.summable_norm_mul_pow ‖z‖ (norm_nonneg _)

/-- For a nonempty matrix dimension the full power series is analytic at
every matrix, with infinite radius in the operator-norm topology. -/
theorem analyticAt_matrix_series [Nonempty ι] (f : EntireCoefficients) (A : Matrix ι ι ℂ) :
    AnalyticAt ℂ f.matrixValue A := by
  let p := FormalMultilinearSeries.ofScalars (Matrix ι ι ℂ) f.coeff
  have hr : p.radius = ∞ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using
      f.summable_norm_mul_pow (r : ℝ) r.coe_nonneg
  have hA : A ∈ Metric.eball (0 : Matrix ι ι ℂ) p.radius := by
    rw [hr]
    exact edist_lt_top _ _
  have hp : AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum f.coeff) A :=
    p.analyticOnNhd A hA
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum] at hp
  exact hp

/-- The majorant at any upper bound on the operator norm also bounds
the norm of the evaluated matrix. -/
theorem norm_matrix_series_le (f : EntireCoefficients) (A : Matrix ι ι ℂ)
    {r : ℝ} (hr : ‖A‖ ≤ r) : ‖f.matrixValue A‖ ≤ f.majorant r := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hr
  exact (norm_tsum_le_tsum_norm (summable_matrix_series_norm f A)).trans
    ((summable_matrix_series_norm f A).tsum_le_tsum (fun n => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((matrix_norm_pow_le A n).trans (pow_le_pow_left₀ (norm_nonneg _) hr n))
          (norm_nonneg _)) (f.summable_norm_mul_pow r h0))

/-- The scalar entire function satisfies the same disk majorant. -/
theorem norm_scalar_series_le (f : EntireCoefficients) (z : ℂ) {r : ℝ} (hr : ‖z‖ ≤ r) :
    ‖f.scalarValue z‖ ≤ f.majorant r := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hr
  have hs : Summable (fun n => ‖f.coeff n * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using f.summable_norm_mul_pow ‖z‖ (norm_nonneg _)
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr n) (norm_nonneg _))
      (f.summable_norm_mul_pow r h0))

/-- The scalar spectral values are bounded on the same disk as the
matrix operator norm. -/
theorem norm_scalar_series_le_of_mem_spectrum [Nonempty ι] (f : EntireCoefficients)
    {A : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) {r : ℝ} (hr : ‖A‖ ≤ r) :
    ‖f.scalarValue z‖ ≤ f.majorant r :=
  norm_scalar_series_le f z ((spectrum.norm_le_norm_of_mem hz).trans hr)

/-- Applying a matrix to a fixed vector is a continuous linear map of
the matrix in finite dimension. -/
private def applyToVector (v : ι → ℂ) : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) :=
  ({ toFun := fun A => A *ᵥ v
     map_add' := fun A B => Matrix.add_mulVec A B v
     map_smul' := fun c A => Matrix.smul_mulVec c A v } :
    Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ)).toContinuousLinearMap

/-- Matrix powers transport an eigenvector with the corresponding
scalar powers. -/
private theorem matrix_pow_mulVec_of_eigen {A : Matrix ι ι ℂ} {v : ι → ℂ} {z : ℂ}
    (h : A *ᵥ v = z • v) (n : ℕ) : A ^ n *ᵥ v = z ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih,
      smul_smul, pow_succ, mul_comm z]

/-- The matrix entire function and its scalar counterpart act
identically on each eigenline. -/
theorem matrix_series_mulVec_of_eigen (f : EntireCoefficients)
    {A : Matrix ι ι ℂ} {v : ι → ℂ} {z : ℂ} (h : A *ᵥ v = z • v) :
    f.matrixValue A *ᵥ v = f.scalarValue z • v := by
  let L := applyToVector v
  have hm := (hasSum_matrix_series f A).mapL L
  have hs := (hasSum_scalar_series f z).smul_const v
  have he (n : ℕ) : L (f.coeff n • A ^ n) = (f.coeff n * z ^ n) • v := by
    change (f.coeff n • A ^ n : Matrix ι ι ℂ) *ᵥ v = _
    rw [Matrix.smul_mulVec, matrix_pow_mulVec_of_eigen h, smul_smul]
  simp only [he] at hm
  exact hm.unique hs

end Qatlib.Concepts.MatrixContour.EntireSeries
