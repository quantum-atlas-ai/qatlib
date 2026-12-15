/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QRegularLS22.MainResults.BlockEncodingCore
public import Qatlib.Concepts.Execution.Machines.LocalMachine.LocalTransport.LeastSquaresOutputSpec
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm

/-!
# Spectral bounds and solution targets for regularized least squares

For the zero-padded augmented matrix of [ChakrabortyMoroliaPeduri2023], Lemma 31
and Theorems 32, 36, and 42 ([arXiv v3](https://arxiv.org/abs/2206.13143v3)),
the spectral norm is comparable to the sum of the
two block norms with dimension-independent constants. A positive Euclidean lower gain
on the penalty gives an effective condition-number bound using the Moore–Penrose inverse.

The exact solution identities use the paper's transpose convention for real data and
penalty matrices represented over the complex state space. Weighted and generalized
regression use a supplied whitening factor with the corresponding Gram matrix.
These identities concern the unnormalized target and give no state-preparation circuit,
success probability, or cost bound.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.QRegularLS22.MainResults

open Qatlib.Papers.QRegularLS22.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {N d : Type} [Fintype N] [Fintype d] [DecidableEq N] [DecidableEq d]

/-- Each coordinate block has Euclidean norm at most that of the full vector,
and the full norm is at most the sum of the two block norms. -/
private theorem split_norm_bounds {I J : Type*} [Fintype I] [Fintype J]
    (x : QState I) (y : QState J) :
    ‖toEuclidean_fromVec x‖ ≤ ‖toEuclidean_fromVec (Sum.elim x y)‖ ∧
      ‖toEuclidean_fromVec y‖ ≤ ‖toEuclidean_fromVec (Sum.elim x y)‖ ∧
      ‖toEuclidean_fromVec (Sum.elim x y)‖ ≤
        ‖toEuclidean_fromVec x‖ + ‖toEuclidean_fromVec y‖ := by
  have hs : ‖toEuclidean_fromVec (Sum.elim x y)‖ ^ 2 =
      ‖toEuclidean_fromVec x‖ ^ 2 + ‖toEuclidean_fromVec y‖ ^ 2 := by
    simp only [norm_toEuclidean_fromVec_sq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hx := norm_nonneg (toEuclidean_fromVec x)
  have hy := norm_nonneg (toEuclidean_fromVec y)
  have hxy := norm_nonneg (toEuclidean_fromVec (Sum.elim x y))
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖toEuclidean_fromVec y‖]) hxy,
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖toEuclidean_fromVec x‖]) hxy,
    le_of_sq_le_sq (by nlinarith [mul_nonneg hx hy]) (add_nonneg hx hy)⟩

/-- Zero extension to the first coordinates of a sum is an isometry. -/
private theorem extend_norm {I J : Type*} [Fintype I] [Fintype J] (x : QState I) :
    ‖toEuclidean_fromVec (Sum.elim x (0 : QState J))‖ = ‖toEuclidean_fromVec x‖ := by
  obtain ⟨hl, -, hu⟩ := split_norm_bounds x (0 : QState J)
  change _ ≤ ‖toEuclidean_fromVec x‖ + ‖(0 : EuclideanSpace ℂ J)‖ at hu
  exact le_antisymm (by simpa using hu) hl

omit [Fintype N] [DecidableEq N] [DecidableEq d] in
/-- The augmented operator acts only on the first column block. -/
private theorem apply_augmented (A L : Matrix N d ℂ) (lam : ℝ) (x y : QState d) :
    augmentedMatrix A L lam *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x) (((Real.sqrt lam : ℂ) • L) *ᵥ x) := by
  rw [augmentedMatrix, real_smul_eq_complex_smul, Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]

omit [Fintype d] [DecidableEq N] [DecidableEq d] in
/-- The adjoint of the augmented operator has zero second output block. -/
private theorem apply_augmented_adjoint (A L : Matrix N d ℂ) (lam : ℝ) (u v : QState N) :
    (augmentedMatrix A L lam)ᴴ *ᵥ Sum.elim u v =
      Sum.elim (Aᴴ *ᵥ u + ((Real.sqrt lam : ℂ) • Lᴴ) *ᵥ v) 0 := by
  rw [augmentedMatrix, real_smul_eq_complex_smul, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_mulVec, Matrix.conjTranspose_smul]
  simp [Function.comp_def]

/-- The minimum-norm solution has zero second column block by self-adjointness of
the projection onto the row space. -/
private theorem augmented_solution_right_zero (A L : Matrix N d ℂ) (lam : ℝ)
    (b : QState (N ⊕ N)) :
    leastSquaresVector (augmentedMatrix A L lam) b ∘ Sum.inr = 0 := by
  let M := augmentedMatrix A L lam
  let x := leastSquaresVector M b
  have hx : (matrixPseudoinverse M * M) *ᵥ x = x :=
    matrixPseudoinverse_mul_mulVec_pseudoinverse M b
  rw [← matrixPseudoinverse_mul_adjoint M, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec] at hx
  let w := (matrixPseudoinverse M)ᴴ *ᵥ x
  have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
    funext i
    cases i <;> rfl
  change Mᴴ *ᵥ w = x at hx
  change (augmentedMatrix A L lam)ᴴ *ᵥ w = x at hx
  rw [← hw, apply_augmented_adjoint] at hx
  change x ∘ Sum.inr = 0
  rw [← hx]
  rfl

omit [DecidableEq N] in
/-- The spectral-norm estimate of Lemma 31 with uniform constants one half and one. -/
public theorem augmented_spectral_norm_bounds (A L : Matrix N d ℂ) (lam : ℝ) :
    (‖A‖ + Real.sqrt lam * ‖L‖) / 2 ≤ ‖augmentedMatrix A L lam‖ ∧
      ‖augmentedMatrix A L lam‖ ≤ ‖A‖ + Real.sqrt lam * ‖L‖ := by
  let B : Matrix N d ℂ := (Real.sqrt lam : ℂ) • L
  let M := augmentedMatrix A L lam
  have hB : ‖B‖ = Real.sqrt lam * ‖L‖ := by
    change ‖(Real.sqrt lam : ℂ) • L‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hB]
  change (‖A‖ + ‖B‖) / 2 ≤ ‖M‖ ∧ ‖M‖ ≤ ‖A‖ + ‖B‖
  constructor
  · have h (x : QState d) :
        ‖toEuclidean_fromVec (Sum.elim (A *ᵥ x) (B *ᵥ x))‖ ≤
          ‖M‖ * ‖toEuclidean_fromVec x‖ := by
      have h := l2_norm_mulVec_fromVec_le (augmentedMatrix A L lam) (Sum.elim x (0 : QState d))
      rw [apply_augmented, extend_norm] at h
      exact h
    have hA : ‖A‖ ≤ ‖M‖ := l2_opNorm_le_of_mulVec_le (norm_nonneg _) A fun x =>
      (split_norm_bounds (A *ᵥ x) (B *ᵥ x)).1.trans (h x)
    have hB' : ‖B‖ ≤ ‖M‖ := l2_opNorm_le_of_mulVec_le (norm_nonneg _) B fun x =>
      (split_norm_bounds (A *ᵥ x) (B *ᵥ x)).2.1.trans (h x)
    linarith
  · refine l2_opNorm_le_of_mulVec_le (by positivity) M fun v => ?_
    let x := v ∘ Sum.inl
    let y := v ∘ Sum.inr
    have hv : Sum.elim x y = v := by
      funext i
      cases i <;> rfl
    change ‖toEuclidean_fromVec (augmentedMatrix A L lam *ᵥ v)‖ ≤ _
    rw [← hv, apply_augmented]
    calc
      _ ≤ ‖toEuclidean_fromVec (A *ᵥ x)‖ + ‖toEuclidean_fromVec (B *ᵥ x)‖ :=
        (split_norm_bounds _ _).2.2
      _ ≤ ‖A‖ * ‖toEuclidean_fromVec x‖ + ‖B‖ * ‖toEuclidean_fromVec x‖ :=
        add_le_add (l2_norm_mulVec_fromVec_le A x) (l2_norm_mulVec_fromVec_le B x)
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left (split_norm_bounds x y).1 (by positivity)

/-- The effective condition number of the padded augmentation is at most the sum
of the block norms divided by the positive lower gain of the scaled penalty.
Taking σ = ‖L‖ / κL gives the bound in Lemma 31. -/
public theorem augmented_effective_condition_le (A L : Matrix N d ℂ) {lam σ : ℝ}
    (hLam : 0 < lam) (hσ : 0 < σ)
    (hL : ∀ x : QState d, σ * ‖toEuclidean_fromVec x‖ ≤ ‖toEuclidean_fromVec (L *ᵥ x)‖) :
    ‖augmentedMatrix A L lam‖ * ‖matrixPseudoinverse (augmentedMatrix A L lam)‖ ≤
      (‖A‖ + Real.sqrt lam * ‖L‖) / (Real.sqrt lam * σ) := by
  let M := augmentedMatrix A L lam
  have hgap : 0 < Real.sqrt lam * σ := mul_pos (Real.sqrt_pos.2 hLam) hσ
  have hInv : ‖matrixPseudoinverse M‖ ≤ (Real.sqrt lam * σ)⁻¹ := by
    refine l2_opNorm_le_of_mulVec_le (inv_nonneg.2 hgap.le) _ fun b => ?_
    let v := leastSquaresVector M b
    let x := v ∘ Sum.inl
    have hv : v = Sum.elim x 0 := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact congrFun (augmented_solution_right_zero A L lam b) i
    have hp := l2_norm_mulVec_fromVec_le (M * matrixPseudoinverse M) b
    have hp' : ‖toEuclidean_fromVec (M *ᵥ v)‖ ≤ ‖toEuclidean_fromVec b‖ := by
      rw [← Matrix.mulVec_mulVec] at hp
      exact hp.trans (mul_le_of_le_one_left (norm_nonneg _)
        (orthogonalProjector_spectralNorm_le_one (matrixPseudoinverse_projectors M).1))
    change ‖toEuclidean_fromVec v‖ ≤ _
    rw [hv, extend_norm, ← div_eq_inv_mul, le_div_iff₀ hgap, mul_comm]
    calc
      _ ≤ Real.sqrt lam * ‖toEuclidean_fromVec (L *ᵥ x)‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hL x) (Real.sqrt_nonneg _)
      _ ≤ ‖toEuclidean_fromVec (M *ᵥ v)‖ := by
        change _ ≤ ‖toEuclidean_fromVec (augmentedMatrix A L lam *ᵥ v)‖
        rw [hv, apply_augmented, Matrix.smul_mulVec]
        have hs : toEuclidean_fromVec ((Real.sqrt lam : ℂ) • (L *ᵥ x)) =
            (Real.sqrt lam : ℂ) • toEuclidean_fromVec (L *ᵥ x) := rfl
        simpa only [hs, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          using (split_norm_bounds (A *ᵥ x) ((Real.sqrt lam : ℂ) • (L *ᵥ x))).2.1
      _ ≤ _ := hp'
  rw [div_eq_mul_inv]
  exact mul_le_mul (augmented_spectral_norm_bounds A L lam).2 hInv
    (norm_nonneg _) (by positivity)

/-- The first block of the augmented pseudoinverse solution satisfies the regularized
normal equation. -/
private theorem augmented_normal (A L : Matrix N d ℂ) {lam : ℝ} (hLam : 0 ≤ lam)
    (b : QState N) :
    (Aᴴ * A + (lam : ℂ) • (Lᴴ * L)) *ᵥ
        (leastSquaresVector (augmentedMatrix A L lam) (Sum.elim b 0) ∘ Sum.inl) =
      Aᴴ *ᵥ b := by
  let M := augmentedMatrix A L lam
  let v := leastSquaresVector M (Sum.elim b 0)
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have hv : Sum.elim x y = v := by
    funext i
    cases i <;> rfl
  have hn := (leastSquares_projection_and_normal M (Sum.elim b 0)).1
  change Mᴴ *ᵥ (M *ᵥ v - Sum.elim b 0) = 0 at hn
  change (augmentedMatrix A L lam)ᴴ *ᵥ (augmentedMatrix A L lam *ᵥ v - Sum.elim b 0) = 0 at hn
  rw [← hv, apply_augmented] at hn
  have hd :
      Sum.elim (A *ᵥ x) (((Real.sqrt lam : ℂ) • L) *ᵥ x) - Sum.elim b 0 =
        Sum.elim (A *ᵥ x - b) (((Real.sqrt lam : ℂ) • L) *ᵥ x) := by
    funext i
    cases i <;> simp
  rw [hd, apply_augmented_adjoint] at hn
  have hz : Aᴴ *ᵥ (A *ᵥ x - b) +
      ((Real.sqrt lam : ℂ) • Lᴴ) *ᵥ (((Real.sqrt lam : ℂ) • L) *ᵥ x) = 0 :=
    funext (fun i => congrFun hn (Sum.inl i))
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hLam, sub_add_eq_add_sub, ← Matrix.add_mulVec, sub_eq_zero] at hz
  exact hz

/-- Whitening with a factor of the data metric yields the metric's normal-equation solution
in the first column block when the regularized Gram matrix is invertible. -/
private theorem whitened_solution (A L : Matrix N d ℂ) (D W : Matrix N N ℂ)
    {lam : ℝ} (hLam : 0 ≤ lam) (hD : Dᴴ * D = W) (b : QState N)
    (hG : IsUnit (Aᴴ * W * A + (lam : ℂ) • (Lᴴ * L)).det) :
    leastSquaresVector (augmentedMatrix (D * A) L lam) (Sum.elim (D *ᵥ b) 0) =
      Sum.elim ((Aᴴ * W * A + (lam : ℂ) • (Lᴴ * L))⁻¹ *ᵥ ((Aᴴ * W) *ᵥ b)) 0 := by
  have hn := augmented_normal (D * A) L hLam (D *ᵥ b)
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Aᴴ Dᴴ (D * A),
    ← Matrix.mul_assoc Dᴴ D A, hD, ← Matrix.mul_assoc Aᴴ W A,
    Matrix.mulVec_mulVec, Matrix.mul_assoc Aᴴ Dᴴ D, hD] at hn
  have hx := congrArg (fun z => (Aᴴ * W * A + (lam : ℂ) • (Lᴴ * L))⁻¹ *ᵥ z) hn
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec] at hx
  funext i
  cases i with
  | inl i => simpa only [Function.comp_apply, Sum.elim_inl, Matrix.mulVec_mulVec] using congrFun hx i
  | inr i => exact congrFun (augmented_solution_right_zero (D * A) L lam (Sum.elim (D *ᵥ b) 0)) i

@[expose] public section

/-- The padded pseudoinverse in Theorem 32 returns the ordinary regularized solution in the
first block for real data and penalty matrices with an invertible regularized Gram matrix. -/
theorem ordinary_solution_eq_augmented (A L : Matrix N d ℂ) {lam : ℝ}
    (hLam : 0 ≤ lam) (hA : Aᴴ = Aᵀ) (hL : Lᴴ = Lᵀ) (b : QState N)
    (hG : IsUnit (Aᵀ * A + (lam : ℂ) • (Lᵀ * L)).det) :
    leastSquaresVector (augmentedMatrix A L lam) (Sum.elim b 0) =
      Sum.elim (regLSVec A L lam b) 0 := by
  have h := whitened_solution A L 1 1 hLam (by simp) b (by simpa [hA, hL] using hG)
  simpa [regLSVec, hA, hL] using h

/-- The whitening reduction of Theorem 36 returns the weighted regularized solution,
using a supplied factor of the weight matrix and an invertible regularized Gram matrix. -/
theorem weighted_solution_eq_augmented (A L : Matrix N d ℂ) (D W : Matrix N N ℂ)
    {lam : ℝ} (hLam : 0 ≤ lam) (hA : Aᴴ = Aᵀ) (hL : Lᴴ = Lᵀ) (hD : Dᴴ * D = W)
    (b : QState N) (hG : IsUnit (Aᵀ * W * A + (lam : ℂ) • (Lᵀ * L)).det) :
    leastSquaresVector (augmentedMatrix (D * A) L lam) (Sum.elim (D *ᵥ b) 0) =
      Sum.elim (weightedLSVec A L W lam b) 0 := by
  simpa [weightedLSVec, hA, hL] using
    whitened_solution A L D W hLam hD b (by simpa [hA, hL] using hG)

/-- The whitening reduction of Theorem 42 returns the generalized regularized solution,
using a supplied factor of inverse covariance and an invertible regularized Gram matrix. -/
theorem generalized_solution_eq_augmented (A L : Matrix N d ℂ) (D Ω : Matrix N N ℂ)
    {lam : ℝ} (hLam : 0 ≤ lam) (hA : Aᴴ = Aᵀ) (hL : Lᴴ = Lᵀ) (hD : Dᴴ * D = Ω⁻¹)
    (b : QState N) (hG : IsUnit (Aᵀ * Ω⁻¹ * A + (lam : ℂ) • (Lᵀ * L)).det) :
    leastSquaresVector (augmentedMatrix (D * A) L lam) (Sum.elim (D *ᵥ b) 0) =
      Sum.elim (generalizedLSVec A L Ω lam b) 0 := by
  simpa [generalizedLSVec, weightedLSVec] using
    weighted_solution_eq_augmented A L D Ω⁻¹ hLam hA hL hD b hG

end

end Qatlib.Papers.QRegularLS22.MainResults
