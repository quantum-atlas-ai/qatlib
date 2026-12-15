/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Precision.FinitePrecision.ComputableInput.DyadicNames
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

/-!
# From scalar enclosures to spectral guarantees

Scalar error bounds control diagonal matrix errors in the Euclidean operator norm and in
the trace norm. The same bounds hold after conjugation by a common unitary basis. A strict
gap from zero also permits exact threshold bits to be computed from rational approximations.
The basis and eigenvalue names must be supplied separately.
-/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Foundations.FinitePrecision.ComputableInput

/-- The positive-side threshold bit of a rational approximation. -/
def positiveBit (q : ℚ) : Bool := decide (0 < q)

/-- If the approximation error is smaller than the distance to zero, the rational
threshold bit correctly identifies the sign of the exact input. -/
theorem positive_bit_correct (q : ℚ) {x e g : ℝ}
    (he : |(q : ℝ) - x| ≤ e) (heg : e < g) (hg : g ≤ |x|) :
    positiveBit q = true ↔ 0 < x := by
  unfold positiveBit
  rw [decide_eq_true_eq]
  have hq : 0 < q ↔ (0 : ℝ) < q := by exact_mod_cast (Iff.rfl : 0 < q ↔ 0 < q)
  rw [hq]
  obtain ⟨hl, hu⟩ := abs_le.mp he
  by_cases hx : 0 < x
  · rw [abs_of_pos hx] at hg
    exact iff_of_true (by linarith) hx
  · rw [abs_of_nonpos (le_of_not_gt hx)] at hg
    exact iff_of_false (by linarith) hx

/-- Computes positive-threshold bits from the dyadic eigenvalue names at a common precision. -/
def spectralMask {ι : Type*} {eigenvalue : ι → ℝ} (a : ∀ i, RealName (eigenvalue i))
    (p : ℕ) (i : ι) :
    Bool :=
  positiveBit (decode p ((a i).numerator p))

/-- One precision sufficient for the common gap yields the correct threshold mask at every
eigenvalue. The gap and precision are shared by the entire family. -/
theorem spectral_mask_correct {ι : Type*} {eigenvalue : ι → ℝ}
    (a : ∀ i, RealName (eigenvalue i)) (p : ℕ)
    {g : ℝ} (hp : radius p < g) (hg : ∀ i, g ≤ |eigenvalue i|) :
    ∀ i, spectralMask a p i = true ↔ 0 < eigenvalue i := fun i =>
  positive_bit_correct _ ((a i).error p) hp (hg i)

/-- Coordinate error at most `e` gives Euclidean vector error at most `√dimension * e`. -/
theorem euclidean_vector_error {ι : Type*} [Fintype ι] (a b : ι → ℂ) {e : ℝ}
    (he : 0 ≤ e) (hab : ∀ i, ‖a i - b i‖ ≤ e) :
    ‖WithLp.toLp 2 (fun i => a i - b i)‖ ≤ Real.sqrt (Fintype.card ι) * e := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) he)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : ι, e ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hab i) 2
    _ = _ := by simp

/-- Pointwise scalar enclosures in a common unitary basis yield an operator error at
most the common radius and a trace norm error at most the dimension times that radius. -/
theorem common_basis_norm_errors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (a b : ι → ℝ) {e : ℝ}
    (he : 0 ≤ e) (hab : ∀ i, |a i - b i| ≤ e) :
    let A := U.val * Matrix.diagonal (fun i => (a i : ℂ)) * U.valᴴ
    let B := U.val * Matrix.diagonal (fun i => (b i : ℂ)) * U.valᴴ
    ‖A - B‖ ≤ e ∧ (A - B).traceNorm ≤ Fintype.card ι * e := by
  dsimp
  let d : ι → ℂ := fun i => ((a i - b i : ℝ) : ℂ)
  have hdiag : Matrix.diagonal (fun i => (a i : ℂ)) -
      Matrix.diagonal (fun i => (b i : ℂ)) = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h, d]
  rw [← sub_mul, ← mul_sub, hdiag]
  have hop : ‖U.val * Matrix.diagonal d * U.valᴴ‖ ≤ e := by
    change ‖(U : Matrix ι ι ℂ) * Matrix.diagonal d * star (U : Matrix ι ι ℂ)‖ ≤ e
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg he).mpr fun i => by
      simpa only [d, Complex.norm_real, Real.norm_eq_abs] using hab i
  refine ⟨hop, ?_⟩
  rw [Matrix.traceNorm_eq_sum_singularValues]
  calc
    _ ≤ ∑ _i : ι, e := Finset.sum_le_sum fun i _ =>
      (Matrix.singularValues_le_opNorm _ i).trans hop
    _ = _ := by simp

/-- Replacing each eigenvalue of a Hermitian matrix by its named dyadic sample bounds
the reconstruction error in the original matrix's operator and trace norms. -/
theorem hermitian_eigenvalue_rounding {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (a : ∀ i, RealName (hA.eigenvalues i)) (p : ℕ) :
    let B := hA.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => ((decode p ((a i).numerator p) : ℝ) : ℂ)) *
      hA.eigenvectorUnitary.valᴴ
    ‖B - A‖ ≤ radius p ∧ (B - A).traceNorm ≤ Fintype.card ι * radius p := by
  have h : 0 ≤ radius p := by unfold radius; positivity
  have hbounds := common_basis_norm_errors hA.eigenvectorUnitary
    (fun i => (decode p ((a i).numerator p) : ℝ)) hA.eigenvalues h
    (fun i => (a i).error p)
  dsimp only at hbounds ⊢
  have hspec : A = hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      hA.eigenvectorUnitary.valᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_eq_conjTranspose] at h
    simpa only [Function.comp_def] using h
  rwa [← hspec] at hbounds

end Qatlib.Foundations.FinitePrecision.ComputableInput
