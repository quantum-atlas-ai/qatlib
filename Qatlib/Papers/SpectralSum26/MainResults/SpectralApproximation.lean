/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# Trace error from uniform spectral approximation

For finite complex Hermitian matrices, a uniform scalar error on the real spectrum controls
the operator norm and the trace error of the functional calculi. For real polynomials the
functional calculus agrees with matrix polynomial evaluation. This supplies the deterministic
error transfer in [EdenhoferHasegawaLeGall2026], Theorems 3.3, 3.5 and 5.2.
The column estimate also bounds the absolute row sums of a sum of sparse interactions
using only their total operator norm and the per-term sparsity.
The sampling guarantees and complexity bounds are outside the scope of this module.

[arXiv v3](https://arxiv.org/pdf/2509.20183v3)
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.SpectralSum26.MainResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared Euclidean length of a matrix column is bounded by the squared operator norm. -/
private theorem column_sq_le (A : Matrix ι ι ℂ) (j : ι) :
    ∑ i, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have he : A.mulVec (Pi.single j (1 : ℂ)) = fun i => A i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  simpa [he, EuclideanSpace.norm_sq_eq] using
    (sq_le_sq₀ (by positivity) (by positivity)).2 h

/-- The uniform mean of the real diagonal entries is the normalized real trace, and the
Euclidean operator norm bounds every sample from either side. -/
theorem diagonal_mean_and_range (A : Matrix ι ι ℂ) :
    (∑ i, (A i i).re) / Fintype.card ι = A.trace.re / Fintype.card ι ∧
      ∀ i, |(A i i).re| ≤ ‖A‖ := by
  constructor
  · simp [Matrix.trace, Complex.re_sum]
  · intro i
    refine (Complex.abs_re_le_norm _).trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    exact (Finset.single_le_sum (f := fun j => ‖A j i‖ ^ 2) (fun j _ => sq_nonneg ‖A j i‖)
      (Finset.mem_univ i)).trans (column_sq_le A i)

/-- The absolute row sum of a matrix with at most `s` nonzero entries in that row is at
most `√s` times its Euclidean operator norm. -/
private theorem sparse_row_bound (A : Matrix ι ι ℂ) (i : ι) (s : ℕ)
    (hs : (Finset.univ.filter fun j => A i j ≠ 0).card ≤ s) :
    ∑ j, ‖A i j‖ ≤ Real.sqrt s * ‖A‖ := by
  classical
  let S := Finset.univ.filter fun j => A i j ≠ 0
  have hrow : ∑ j, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    simpa [Matrix.conjTranspose_apply, Matrix.l2_opNorm_conjTranspose] using
      column_sq_le A.conjTranspose i
  have hsum : ∑ j ∈ S, ‖A i j‖ = ∑ j, ‖A i j‖ := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    have hz : A i j = 0 := by simpa [S] using hj
    simp [hz]
  rw [← hsum]
  calc
    ∑ j ∈ S, ‖A i j‖ ≤ Real.sqrt S.card * Real.sqrt (∑ j ∈ S, ‖A i j‖ ^ 2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun j => ‖A i j‖)
    _ ≤ Real.sqrt s * ‖A‖ := by
      apply mul_le_mul
      · exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
      · rw [← Real.sqrt_sq (norm_nonneg A)]
        exact Real.sqrt_le_sqrt
          ((Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)).trans hrow)
      · positivity
      · positivity

/-- If each interaction has at most `2^k` nonzero entries per row and the total
Euclidean operator norm of the interactions is at most one, every absolute row sum
of the Hamiltonian is bounded by the single constant `√(2^k)`. For Hermitian
interactions this also bounds every absolute column sum. -/
theorem interaction_row_sum_bound {κ : Type*} [Fintype κ] (H : κ → Matrix ι ι ℂ) (k : ℕ)
    (hs : ∀ t i, (Finset.univ.filter fun j => H t i j ≠ 0).card ≤ 2 ^ k)
    (hstrength : ∑ t, ‖H t‖ ≤ 1) :
    ∀ i : ι, ∑ j, ‖(∑ t, H t) i j‖ ≤ Real.sqrt ↑((2 : ℕ) ^ k) := by
  intro i
  calc
    ∑ j, ‖(∑ t, H t) i j‖ ≤ ∑ j, ∑ t, ‖H t i j‖ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.sum_apply] using norm_sum_le Finset.univ (fun t => H t i j)
    _ = ∑ t, ∑ j, ‖H t i j‖ := Finset.sum_comm
    _ ≤ ∑ t, Real.sqrt ↑((2 : ℕ) ^ k) * ‖H t‖ :=
      Finset.sum_le_sum fun t _ => sparse_row_bound (H t) i (2 ^ k) (hs t i)
    _ ≤ Real.sqrt ↑((2 : ℕ) ^ k) := by
      simpa only [Finset.mul_sum, mul_one] using
        mul_le_mul_of_nonneg_left hstrength (Real.sqrt_nonneg ↑((2 : ℕ) ^ k))

variable {A : Matrix ι ι ℂ} {f : ℝ → ℝ} {p : Polynomial ℝ} {ε : ℝ}

/-- A uniform scalar approximation on the real spectrum bounds the matrix error in the
Euclidean operator norm by the same tolerance, and the real trace error by the tolerance
times the dimension. -/
theorem polynomial_spectral_and_trace_error (hA : A.IsHermitian) (hε : 0 ≤ ε)
    (h : ∀ x ∈ spectrum ℝ A, |f x - p.eval x| ≤ ε) :
    ‖cfc f A - Polynomial.aeval A p‖ ≤ ε ∧
      |(cfc f A).trace.re - (Polynomial.aeval A p).trace.re| ≤ Fintype.card ι * ε := by
  have hf : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hpoly : ContinuousOn p.eval (spectrum ℝ A) := p.continuous.continuousOn
  have hcfc : cfc (fun x => f x - p.eval x) A = cfc f A - Polynomial.aeval A p := by
    rw [cfc_sub f p.eval A hf hpoly, cfc_polynomial p A hA.isSelfAdjoint]
  have hop : ‖cfc f A - Polynomial.aeval A p‖ ≤ ε := by
    rw [← hcfc]
    exact norm_cfc_le hε h
  refine ⟨hop, ?_⟩
  rw [← Complex.sub_re, ← Matrix.trace_sub]
  generalize cfc f A - Polynomial.aeval A p = B at hop ⊢
  rw [Matrix.trace, Complex.re_sum]
  calc
    |∑ i, (B i i).re| ≤ ∑ i, |(B i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, ε := Finset.sum_le_sum fun i _ =>
      ((diagonal_mean_and_range B).2 i).trans hop
    _ = Fintype.card ι * ε := by simp

/-- A normalized polynomial trace estimate with additive error `η` has spectral-sum
error at most `η + ε` when the uniform scalar approximation error is at most `ε`. -/
theorem normalized_spectral_estimate_error [Nonempty ι] (hA : A.IsHermitian)
    (hε : 0 ≤ ε) (h : ∀ x ∈ spectrum ℝ A, |f x - p.eval x| ≤ ε)
    {η z : ℝ} (hz : |z - (Polynomial.aeval A p).trace.re / Fintype.card ι| ≤ η) :
    |z - (cfc f A).trace.re / Fintype.card ι| ≤ η + ε := by
  have hdim : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hbias : |(cfc f A).trace.re / Fintype.card ι -
      (Polynomial.aeval A p).trace.re / Fintype.card ι| ≤ ε := by
    rw [← sub_div, abs_div, abs_of_pos hdim, div_le_iff₀ hdim, mul_comm]
    exact (polynomial_spectral_and_trace_error hA hε h).2
  exact (abs_sub_le z _ _).trans
    (add_le_add hz (by simpa only [abs_sub_comm] using hbias))

/-- Scalar approximation with tolerance `(b - a) / (3 * dimension)` transfers both
unnormalized trace promises to polynomial trace promises separated by `(b - a) / 3`. -/
theorem polynomial_trace_thresholds [Nonempty ι] (hA : A.IsHermitian)
    {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ spectrum ℝ A, |f x - p.eval x| ≤ (b - a) / (3 * Fintype.card ι)) :
    ((cfc f A).trace.re ≤ a → (Polynomial.aeval A p).trace.re ≤ a + (b - a) / 3) ∧
    (b ≤ (cfc f A).trace.re → b - (b - a) / 3 ≤ (Polynomial.aeval A p).trace.re) ∧
    b - (b - a) / 3 - (a + (b - a) / 3) = (b - a) / 3 := by
  have hdim : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hscale : (Fintype.card ι : ℝ) * ((b - a) / (3 * Fintype.card ι)) =
      (b - a) / 3 := by field_simp [hdim.ne']
  have hε : 0 ≤ (b - a) / (3 * (Fintype.card ι : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  have hbias := (polynomial_spectral_and_trace_error hA hε h).2
  rw [hscale, abs_le] at hbias
  exact ⟨fun ha => by linarith [hbias.1], fun hb => by linarith [hbias.2], by ring⟩

end Qatlib.Papers.SpectralSum26.MainResults
