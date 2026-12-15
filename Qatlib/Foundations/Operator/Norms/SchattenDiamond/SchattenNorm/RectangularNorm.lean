/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Norms.SchattenDiamond.SchattenNorm.IsometricCorners

/-!
# Schatten norms of rectangular complex matrices

The exponent ranges over real numbers at least one and an infinity endpoint. Finite norms
use one singular value per column, including the zeros from the Gram matrix. Infinity
uses the Euclidean operator norm. The isometric corner and product estimates preserve
these conventions in zero dimensions as well. This module concerns matrices and their
products, with no amplification over superoperators.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Qatlib.Foundations.SchattenDiamond.SchattenNorm

/-- A Schatten exponent is either a finite real number at least one or infinity. -/
inductive Exponent where
  | finite (p : ℝ) (hp : 1 ≤ p)
  | infinity

namespace Exponent

/-- The reciprocal of an exponent, with reciprocal zero at infinity. -/
noncomputable def reciprocal : Exponent → ℝ
  | finite p _ => p⁻¹
  | infinity => 0

/-- The trace-norm exponent. -/
def one : Exponent := finite 1 le_rfl

/-- The Hilbert–Schmidt exponent. -/
def two : Exponent := finite 2 (by norm_num)

end Exponent

variable {M N K D E : Type} [Fintype M] [Fintype N] [Fintype K] [Fintype D] [Fintype E]
  [DecidableEq M] [DecidableEq N] [DecidableEq K] [DecidableEq D] [DecidableEq E]

/-- The singular values of a rectangular matrix, indexed by the columns with zero padding. -/
noncomputable def gramSingularValues (A : Matrix M N ℂ) (i : N) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The Schatten norm at a finite exponent or the Euclidean operator norm at infinity. -/
noncomputable def schattenNorm (p : Exponent) (A : Matrix M N ℂ) : ℝ :=
  match p with
  | .finite q _ => (∑ i, gramSingularValues A i ^ q) ^ q⁻¹
  | .infinity => ‖A‖

omit [DecidableEq M] in
/-- A finite Schatten norm is the reciprocal-exponent power of the sum of the singular
values raised to that exponent. -/
theorem schattenNorm_finite (p : ℝ) (hp : 1 ≤ p) (A : Matrix M N ℂ) :
    schattenNorm (.finite p hp) A = (∑ i, gramSingularValues A i ^ p) ^ p⁻¹ := rfl

omit [DecidableEq M] in
/-- The infinity endpoint is the Euclidean operator norm. -/
@[simp] theorem schattenNorm_infinity (A : Matrix M N ℂ) :
    schattenNorm .infinity A = ‖A‖ := rfl

omit [DecidableEq M] in
/-- The exponent-one endpoint is the rectangular trace norm. -/
@[simp] theorem schattenNorm_one (A : Matrix M N ℂ) :
    schattenNorm .one A = A.traceNorm := by
  unfold Exponent.one
  rw [schattenNorm_finite]
  simp only [inv_one, Real.rpow_one, gramSingularValues]
  rw [spectral_sum_eq_trace]
  unfold Matrix.traceNorm
  rw [CFC.sqrt_eq_real_sqrt (Aᴴ * A)
    (Matrix.nonneg_iff_posSemidef.mpr A.posSemidef_conjTranspose_mul_self),
    cfcₙ_eq_cfc]
  rfl

/-- On a square matrix, the finite Schatten norm agrees with the Physlib Schatten norm. -/
theorem schattenNorm_eq_physlib (p : ℝ) (hp : 1 ≤ p) (A : Matrix N N ℂ) :
    schattenNorm (.finite p hp) A = _root_.schattenNorm A p := by
  rw [schattenNorm_finite, schattenNorm_eq_sum_singularValues_rpow A (by linarith), one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues =
      (Matrix.isHermitian_mul_conjTranspose_self Aᴴ).eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, Matrix.conjTranspose_conjTranspose]
  simp [gramSingularValues, singularValues, he]

omit [DecidableEq M] in
/-- The even Schatten moment is the real trace of the corresponding power of the Gram matrix. -/
theorem schattenNorm_even_moment (A : Matrix M N ℂ) (k : ℕ) (hk : 0 < k) :
    schattenNorm (.finite (2 * (k : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 2 * k))) A ^
        (2 * k : ℕ) = (Matrix.trace ((Aᴴ * A) ^ k)).re := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : ∀ i : N, gramSingularValues A i ^ (2 * (k : ℝ)) =
      ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i) ^ k := by
    intro i
    rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, gramSingularValues, Real.sq_sqrt
        (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)]
  have hsum : 0 ≤ ∑ i, gramSingularValues A i ^ (2 * (k : ℝ)) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [schattenNorm_finite, ← Real.rpow_natCast, ← Real.rpow_mul hsum,
    show (2 * (k : ℝ))⁻¹ * ((2 * k : ℕ) : ℝ) = 1 by
      push_cast
      field_simp,
    Real.rpow_one]
  simp_rw [hs]
  let H : HermitianMat N ℂ := ⟨Aᴴ * A, Matrix.isHermitian_conjTranspose_mul_self A⟩
  have ht := H.trace_cfc_eq (fun x : ℝ => x ^ k)
  rw [HermitianMat.cfc_pow, HermitianMat.trace_eq_re_trace, HermitianMat.mat_pow] at ht
  exact ht.symm

omit [DecidableEq M] in
/-- The exponent-two endpoint is the Frobenius norm, given by the entrywise Euclidean norm. -/
theorem schattenNorm_two (A : Matrix M N ℂ) :
    schattenNorm .two A = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  have h := schattenNorm_even_moment A 1 (by decide)
  norm_num [Exponent.two] at h ⊢
  have ht : (Matrix.trace (Aᴴ * A)).re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    rw [Finset.sum_comm]
  rw [ht] at h
  have hn : 0 ≤ schattenNorm (.finite 2 (by norm_num)) A := by
    rw [schattenNorm_finite]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (Real.sqrt_nonneg _) _) _
  rw [← h, Real.sqrt_sq hn]

omit [DecidableEq M] in
/-- Every Schatten norm is nonnegative. -/
theorem schattenNorm_nonneg (p : Exponent) (A : Matrix M N ℂ) : 0 ≤ schattenNorm p A := by
  cases p with
  | finite p hp =>
    rw [schattenNorm_finite]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (Real.sqrt_nonneg _) _) _
  | infinity => exact norm_nonneg _

omit [DecidableEq M] in
/-- The zero matrix has Schatten norm zero at every exponent. -/
@[simp] theorem schattenNorm_zero (p : Exponent) :
    schattenNorm p (0 : Matrix M N ℂ) = 0 := by
  cases p with
  | finite p hp =>
    rw [schattenNorm_finite]
    have h₀ : p ≠ 0 := by linarith
    have he : (Matrix.isHermitian_conjTranspose_mul_self (0 : Matrix M N ℂ)).eigenvalues = 0 :=
      ((Matrix.isHermitian_conjTranspose_mul_self (0 : Matrix M N ℂ)).eigenvalues_eq_zero_iff).2
        (by simp)
    simp only [gramSingularValues]
    rw [he]
    simp only [Pi.zero_apply, Real.sqrt_zero, Real.zero_rpow h₀, Finset.sum_const_zero,
      Real.zero_rpow (inv_ne_zero h₀)]
  | infinity => exact norm_zero

omit [DecidableEq M] in
/-- A rectangular matrix with an empty row or column type has Schatten norm zero. -/
theorem schattenNorm_empty (p : Exponent) (A : Matrix M N ℂ) (h : IsEmpty M ∨ IsEmpty N) :
    schattenNorm p A = 0 := by
  suffices A = 0 by simp [this]
  ext i j
  exact h.elim (fun hi => (hi.false i).elim) (fun hj => (hj.false j).elim)

/-- Isometric embeddings preserve every Schatten norm, including the infinity endpoint. -/
theorem schattenNorm_embed (p : Exponent) (U : Matrix D M ℂ) (V : Matrix E N ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (A : Matrix M N ℂ) :
    schattenNorm p (embed U V A) = schattenNorm p A := by
  cases p with
  | finite p hp =>
    simp only [schattenNorm_finite, gramSingularValues]
    apply congrArg (fun x : ℝ => x ^ p⁻¹)
    have hg : (embed U V A)ᴴ * embed U V A = V * (Aᴴ * A) * Vᴴ := by
      simp only [embed, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    have he := spectral_sum_corner V hV (Aᴴ * A)
      (Matrix.isHermitian_conjTranspose_mul_self A)
      (fun x : ℝ => (Real.sqrt x) ^ p)
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp Real.continuous_sqrt)
      (by simp [Real.zero_rpow (by linarith : p ≠ 0)])
    simpa only [← hg] using he
  | infinity => exact opnorm_embed U V hU hV A

/-- Independent unitary changes of the row and column bases preserve the Schatten norm. -/
theorem schattenNorm_unitary (p : Exponent) (A : Matrix M N ℂ)
    (U : Matrix.unitaryGroup M ℂ) (V : Matrix.unitaryGroup N ℂ) :
    schattenNorm p (U.val * A * V.valᴴ) = schattenNorm p A :=
  schattenNorm_embed p U.val V.val
    ((Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.prop).1
    ((Matrix.mem_unitaryGroup_iff_isometry V.val).mp V.prop).1 A

/-- The Schatten norm of a nonnegative diagonal is the scalar power-sum norm of its diagonal. -/
theorem schattenNorm_diagonal (p : ℝ) (hp : 1 ≤ p) (s : N → ℝ) (hs : ∀ i, 0 ≤ s i) :
    schattenNorm (.finite p hp) (Matrix.diagonal fun i => (s i : ℂ)) =
      (∑ i, s i ^ p) ^ p⁻¹ := by
  let A : Matrix N N ℂ := Matrix.diagonal fun i => (s i : ℂ)
  let hA := Matrix.isHermitian_conjTranspose_mul_self A
  have hg : Aᴴ * A = Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
    simp [A, Matrix.diagonal_mul_diagonal, pow_two]
  change schattenNorm (.finite p hp) A = _
  rw [schattenNorm_finite]
  congr 1
  change ∑ i, (Real.sqrt (hA.eigenvalues i)) ^ p = _
  obtain ⟨e, he⟩ := hA.eigenvalues_eq_of_unitary_similarity_diagonal
    (U := 1) (one_mem _) (f := fun i => s i ^ 2) (by simpa using hg)
  calc
    _ = ∑ i, (Real.sqrt (hA.eigenvalues (e i))) ^ p :=
      (e.sum_comp (fun i => (Real.sqrt (hA.eigenvalues i)) ^ p)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show hA.eigenvalues (e i) = s i ^ 2 from congrFun he i, Real.sqrt_sq (hs i)]

/-- Conjugate transposition preserves every rectangular Schatten norm. -/
theorem schattenNorm_conjTranspose (p : Exponent) (A : Matrix M N ℂ) :
    schattenNorm p Aᴴ = schattenNorm p A := by
  cases p with
  | infinity => exact Matrix.l2_opNorm_conjTranspose A
  | finite p hp =>
    let U := coordM (M := M) (N := N) (K := PEmpty)
    let V := coordN (M := M) (N := N) (K := PEmpty)
    have hU : Uᴴ * U = 1 := coordM_iso
    have hV : Vᴴ * V = 1 := coordN_iso
    rw [← schattenNorm_embed (.finite p hp) V U hV hU Aᴴ,
      ← schattenNorm_embed (.finite p hp) U V hU hV A]
    have he : embed V U Aᴴ = (embed U V A)ᴴ := by
      simp [embed, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [he]
    simp only [schattenNorm_finite, gramSingularValues]
    let B := embed U V A
    have heig : (Matrix.isHermitian_conjTranspose_mul_self Bᴴ).eigenvalues =
        (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues := by
      rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, Matrix.conjTranspose_conjTranspose]
      exact Matrix.charpoly_mul_comm B Bᴴ
    rw [heig]

/-- For square matrices, an operator-norm factor bounds the singular value power sum
of a product by weak log-majorization. -/
private theorem square_finite_mul_le_op (p : ℝ) (hp : 1 ≤ p) (A B : Matrix N N ℂ) :
    schattenNorm (.finite p hp) (A * B) ≤ ‖A‖ * schattenNorm (.finite p hp) B := by
  have hp₀ : 0 < p := by linarith
  have hbound (i : Fin (Fintype.card N)) : singularValuesSorted A i ≤ ‖A‖ := by
    have hc : 0 < Fintype.card N := (Nat.zero_le i.val).trans_lt i.isLt
    let : NeZero (Fintype.card N) := ⟨hc.ne'⟩
    apply ((singularValuesSorted_antitone A) (Fin.zero_le i)).trans
    change singularValuesSorted A ⟨0, hc⟩ ≤ ‖A‖
    rw [singularValuesSorted_zero_eq_sup A hc, Finset.sup'_le_iff]
    exact fun j _ => Matrix.singularValues_le_opNorm A j
  simp only [schattenNorm_eq_physlib, schattenNorm_eq_sum_singularValues_rpow _ hp₀,
    sum_singularValues_rpow_eq_sum_sorted]
  calc
    _ ≤ (∑ i, singularValuesSorted A i ^ p * singularValuesSorted B i ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (singularValuesSorted_nonneg _ _) _)
        (sum_rpow_singularValues_mul_le A B hp₀) (by positivity)
    _ ≤ (∑ i, ‖A‖ ^ p * singularValuesSorted B i ^ p) ^ (1 / p) := by
      apply Real.rpow_le_rpow
      · exact Finset.sum_nonneg fun _ _ => mul_nonneg
          (Real.rpow_nonneg (singularValuesSorted_nonneg _ _) _)
          (Real.rpow_nonneg (singularValuesSorted_nonneg _ _) _)
      · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (singularValuesSorted_nonneg _ _) (hbound i) hp₀.le)
          (Real.rpow_nonneg (singularValuesSorted_nonneg _ _) _)
      · positivity
    _ = _ := by
      rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg A) _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (singularValuesSorted_nonneg _ _) _),
        ← Real.rpow_mul (norm_nonneg A), mul_one_div_cancel hp₀.ne', Real.rpow_one]

/-- Rectangular Schatten Hölder inequality, including either operator-norm factor and
the operator-norm product endpoint. -/
private theorem square_schattenNorm_mul_le (r p q : Exponent) (A B : Matrix N N ℂ)
    (h : r.reciprocal = p.reciprocal + q.reciprocal) :
    schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B := by
  cases r <;> cases p <;> cases q <;> simp only [Exponent.reciprocal, add_zero, zero_add] at h
  · rename_i r hr p hp q hq
    simpa only [schattenNorm_eq_physlib] using
      (_root_.schattenNorm_mul_le A B (r := r) (p := p) (q := q)
        (by linarith) (by linarith) (by linarith) (by simpa only [one_div] using h))
  · rename_i r hr p hp
    have he := inv_injective h
    subst p
    calc
      _ = schattenNorm (.finite r hr) (Bᴴ * Aᴴ) := by
        rw [← Matrix.conjTranspose_mul, schattenNorm_conjTranspose]
      _ ≤ ‖Bᴴ‖ * schattenNorm (.finite r hr) Aᴴ := square_finite_mul_le_op r hr Bᴴ Aᴴ
      _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, schattenNorm_conjTranspose,
        mul_comm, schattenNorm_infinity]
  · rename_i r hr q hq
    have he := inv_injective h
    subst q
    exact square_finite_mul_le_op r hr A B
  · rename_i r hr
    exact (inv_ne_zero (by linarith : r ≠ 0) h).elim
  · rename_i p hp q hq
    have hp' : 0 < p⁻¹ := inv_pos.mpr (by linarith)
    have hq' : 0 < q⁻¹ := inv_pos.mpr (by linarith)
    linarith
  · rename_i p hp
    exact (inv_ne_zero (by linarith : p ≠ 0) h.symm).elim
  · rename_i q hq
    exact (inv_ne_zero (by linarith : q ≠ 0) h.symm).elim
  · exact Matrix.l2_opNorm_mul A B

/-- Hölder bounds the Schatten norm of a rectangular product for conjugate reciprocal sums,
including either operator-norm factor and the operator-norm product endpoint. -/
theorem schattenNorm_mul_le (r p q : Exponent) (A : Matrix M N ℂ) (B : Matrix N K ℂ)
    (h : r.reciprocal = p.reciprocal + q.reciprocal) :
    schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B := by
  let U := coordM (M := M) (N := N) (K := K)
  let V := coordN (M := M) (N := N) (K := K)
  let W := coordK (M := M) (N := N) (K := K)
  have hU : Uᴴ * U = 1 := coordM_iso
  have hV : Vᴴ * V = 1 := coordN_iso
  have hW : Wᴴ * W = 1 := coordK_iso
  have hs := square_schattenNorm_mul_le r p q (embed U V A) (embed V W B) h
  rwa [← embed_mul U V W hV, schattenNorm_embed r U W hU hW,
    schattenNorm_embed p U V hU hV, schattenNorm_embed q V W hV hW] at hs

/-- The entrywise multiplier whose symbol is the product of a row and a column factor. -/
def rowColumnSchur (u : M → ℂ) (v : N → ℂ) (A : Matrix M N ℂ) : Matrix M N ℂ :=
  fun i j => u i * v j * A i j

/-- A row-column Schur multiplier has a uniform Schatten bound given by the product of
the sup norms of its row and column factors. -/
theorem schattenNorm_rowColumnSchur_le (p : Exponent) (u : M → ℂ) (v : N → ℂ) :
    ∀ A : Matrix M N ℂ, schattenNorm p (rowColumnSchur u v A) ≤ ‖u‖ * ‖v‖ * schattenNorm p A := by
  intro A
  have he : rowColumnSchur u v A = Matrix.diagonal u * A * Matrix.diagonal v := by
    ext i j
    simp only [rowColumnSchur, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [he]
  calc
    _ ≤ schattenNorm p (Matrix.diagonal u * A) * ‖Matrix.diagonal v‖ :=
      schattenNorm_mul_le p p .infinity _ _ (by simp [Exponent.reciprocal])
    _ ≤ (‖Matrix.diagonal u‖ * schattenNorm p A) * ‖Matrix.diagonal v‖ :=
      mul_le_mul_of_nonneg_right
        (schattenNorm_mul_le p .infinity p _ _ (by simp [Exponent.reciprocal])) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]; ring

end Qatlib.Foundations.SchattenDiamond.SchattenNorm
