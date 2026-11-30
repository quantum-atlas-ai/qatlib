/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral bound for the killed block

Lemma 8 of [Itakura, *Quantum Algorithm for Commutativity Testing of a Matrix
Set*, arXiv:quant-ph/0509206v1](https://arxiv.org/pdf/quant-ph/0509206v1)
uses the absolute gap of a finite symmetric Markov chain. We express the
gap on the orthogonal complement of the constant vector by its absolute
Rayleigh bound, and prove the contraction of the unmarked principal block.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators Matrix
open Matrix

namespace Qatlib.Papers.CommuteTest05.ChainHitting

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal block on the states left unmarked. -/
def killedBlock (P : Matrix ι ι ℝ) (U : Finset ι) : Matrix U U ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- The fraction of states outside the unmarked set. -/
def markedFraction (U : Finset ι) : ℝ := 1 - (U.card : ℝ) / Fintype.card ι

/-- A finite real matrix acting continuously on its Euclidean coordinate space. -/
def euclideanOperator (A : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq ι] in
private theorem markedFraction_mem_unit (U : Finset ι) [Nonempty ι] :
    0 ≤ markedFraction U ∧ markedFraction U ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hU : (U.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast U.card_le_univ
  constructor
  · exact sub_nonneg.mpr ((div_le_one hN).2 hU)
  · exact sub_le_self _ (div_nonneg (by positivity) hN.le)

omit [DecidableEq ι] in
private theorem sum_supported (U : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, i ∉ U → f i = 0) : (∑ i, f i) = ∑ i ∈ U, f i := by
  symm
  exact Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => hf i hi)

omit [DecidableEq ι] in
/-- The quadratic-form estimate for vectors vanishing at each marked state. -/
theorem killed_rayleigh_bound [Nonempty ι] (P : Matrix ι ι ℝ) (U : Finset ι)
    (hP : P.IsSymm) (hrow : ∀ i, ∑ j, P i j = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ y : ι → ℝ, (∑ i, y i) = 0 →
      |y ⬝ᵥ (P *ᵥ y)| ≤ (1 - δ) * (y ⬝ᵥ y))
    (x : ι → ℝ) (hsupport : ∀ i, i ∉ U → x i = 0) :
    |x ⬝ᵥ (P *ᵥ x)| ≤ (1 - δ * markedFraction U) * (x ⬝ᵥ x) := by
  let N : ℝ := Fintype.card ι
  let a : ℝ := (∑ i, x i) / N
  let c : ι → ℝ := fun _ => a
  let y : ι → ℝ := x - c
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card ι
    exact_mod_cast Fintype.card_pos
  have ha : (∑ i, x i) = N * a := by
    exact (div_mul_cancel₀ _ hN.ne').symm.trans (mul_comm a N)
  have hsum : (∑ i, y i) = 0 := by
    change (∑ i, (x i - a)) = 0
    rw [Finset.sum_sub_distrib, ha]
    simp [N, nsmul_eq_mul]
  have hx : x = y + c := by
    funext i
    change x i = x i - a + a
    ring
  have hc : c ⬝ᵥ c = N * a ^ 2 := by
    simp [c, N, dotProduct, nsmul_eq_mul, pow_two]
  have hyc : y ⬝ᵥ c = 0 := by
    change (∑ i, y i * a) = 0
    rw [← Finset.sum_mul, hsum, zero_mul]
  have hcy : c ⬝ᵥ y = 0 := by rwa [dotProduct_comm]
  have hPc : P *ᵥ c = c := by
    funext i
    change (∑ j, P i j * a) = a
    rw [← Finset.sum_mul, hrow, one_mul]
  have hcross : c ⬝ᵥ (P *ᵥ y) = 0 := by
    rw [hP.dotProduct_mulVec_comm, hPc, hyc]
  have hnorm : x ⬝ᵥ x = y ⬝ᵥ y + N * a ^ 2 := by
    calc
      _ = (y + c) ⬝ᵥ (y + c) := by rw [← hx]
      _ = _ := by rw [add_dotProduct, dotProduct_add, dotProduct_add, hc, hyc, hcy, zero_add, add_zero]
  have hform : x ⬝ᵥ (P *ᵥ x) = y ⬝ᵥ (P *ᵥ y) + N * a ^ 2 := by
    calc
      _ = (y + c) ⬝ᵥ (P *ᵥ (y + c)) := by rw [← hx]
      _ = _ := by
        rw [Matrix.mulVec_add, hPc, add_dotProduct, dotProduct_add, dotProduct_add,
          hyc, hcross, hc, zero_add, add_zero]
  have hsq : (∑ i, x i ^ 2) = x ⬝ᵥ x := by simp only [dotProduct, pow_two]
  have hCS : (N * a) ^ 2 ≤ (U.card : ℝ) * (x ⬝ᵥ x) := by
    have h := sq_sum_le_card_mul_sum_sq (s := U) (f := x)
    rw [← sum_supported U x hsupport, ← sum_supported U (fun i => x i ^ 2)] at h
    · rwa [ha, hsq] at h
    · intro i hi
      simp [hsupport i hi]
  have hconst : N * a ^ 2 ≤ (U.card : ℝ) / N * (x ⬝ᵥ x) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hN).mpr
    calc
      (N * a ^ 2) * N = (N * a) ^ 2 := by ring
      _ ≤ (U.card : ℝ) * (x ⬝ᵥ x) := hCS
  calc
    |x ⬝ᵥ (P *ᵥ x)| = |y ⬝ᵥ (P *ᵥ y) + N * a ^ 2| := by rw [hform]
    _ ≤ |y ⬝ᵥ (P *ᵥ y)| + |N * a ^ 2| := abs_add_le _ _
    _ = |y ⬝ᵥ (P *ᵥ y)| + N * a ^ 2 := by rw [abs_of_nonneg (mul_nonneg hN.le (sq_nonneg a))]
    _ ≤ (1 - δ) * (y ⬝ᵥ y) + N * a ^ 2 := add_le_add_left (hgap y hsum) _
    _ = (1 - δ) * (x ⬝ᵥ x) + δ * (N * a ^ 2) := by rw [hnorm]; ring
    _ ≤ (1 - δ) * (x ⬝ᵥ x) + δ * ((U.card : ℝ) / N * (x ⬝ᵥ x)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hconst hδ) _
    _ = (1 - δ * markedFraction U) * (x ⬝ᵥ x) := by unfold markedFraction N; ring

omit [DecidableEq ι] in
private theorem sum_subtype_supported (U : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, i ∉ U → f i = 0) :
    (∑ i : U, f i) = ∑ i, f i := by
  rw [sum_supported U f hf]
  exact (Finset.sum_subtype U (fun _ => Iff.rfl) f).symm

private theorem killed_forms (P : Matrix ι ι ℝ) (U : Finset ι) (v : U → ℝ) :
    ∃ x : ι → ℝ, (∀ i, i ∉ U → x i = 0) ∧
      v ⬝ᵥ (killedBlock P U *ᵥ v) = x ⬝ᵥ (P *ᵥ x) ∧ v ⬝ᵥ v = x ⬝ᵥ x := by
  let x (i : ι) : ℝ := if hi : i ∈ U then v ⟨i, hi⟩ else 0
  have hzero (i : ι) (hi : i ∉ U) : x i = 0 := dite_eq_right hi
  have hval (i : U) : x i = v i := dite_eq_left i.property
  have hmul (i : U) : (killedBlock P U *ᵥ v) i = (P *ᵥ x) i := by
    change (∑ j : U, P i j * v j) = ∑ j, P i j * x j
    have h := sum_subtype_supported U (fun j => P i j * x j) (by
      intro j hj
      rw [hzero j hj, mul_zero])
    simpa only [hval] using h
  refine ⟨x, hzero, ?_, ?_⟩
  · unfold dotProduct
    simp_rw [hmul]
    have h := sum_subtype_supported U (fun i => x i * (P *ᵥ x) i) (by
      intro i hi
      rw [hzero i hi, zero_mul])
    simpa only [hval] using h
  · unfold dotProduct
    have h := sum_subtype_supported U (fun i => x i * x i) (by
      intro i hi
      rw [hzero i hi, zero_mul])
    simpa only [hval] using h

private theorem euclidean_form (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (euclideanOperator A).reApplyInnerSelf v = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  change RCLike.re (inner ℝ (A.toEuclideanLin v) v) = _
  rw [Matrix.toLpLin_apply]
  simp [PiLp.inner_apply, dotProduct]

/-- The unmarked principal block contracts by at least the product of the
absolute Rayleigh gap and the actual marked fraction. -/
theorem killed_block_opNorm_le [Nonempty ι] (P : Matrix ι ι ℝ) (U : Finset ι)
    (hP : P.IsSymm) (hrow : ∀ i, ∑ j, P i j = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hgap : ∀ y : ι → ℝ, (∑ i, y i) = 0 →
      |y ⬝ᵥ (P *ᵥ y)| ≤ (1 - δ) * (y ⬝ᵥ y)) :
    ‖euclideanOperator (killedBlock P U)‖ ≤ 1 - δ * markedFraction U := by
  let A := killedBlock P U
  have hsym : (euclideanOperator A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (hP.submatrix Subtype.val))
  have hnonneg : 0 ≤ 1 - δ * markedFraction U := by
    obtain ⟨hmark₀, hmark₁⟩ := markedFraction_mem_unit U
    apply sub_nonneg.mpr
    calc
      δ * markedFraction U ≤ 1 * markedFraction U := mul_le_mul_of_nonneg_right hδ₁ hmark₀
      _ ≤ 1 := by simpa only [one_mul] using hmark₁
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsym]
  apply ciSup_le
  intro v
  by_cases hv : v = 0
  · simpa [hv] using hnonneg
  have hn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hn, div_le_iff₀ hn,
    euclidean_form, EuclideanSpace.real_norm_sq_eq]
  obtain ⟨x, hx, hform, hnorm⟩ := killed_forms P U v.ofLp
  change |v.ofLp ⬝ᵥ (killedBlock P U *ᵥ v.ofLp)| ≤
    (1 - δ * markedFraction U) * ∑ i, (v.ofLp i) ^ 2
  simp only [pow_two]
  change |v.ofLp ⬝ᵥ (killedBlock P U *ᵥ v.ofLp)| ≤
    (1 - δ * markedFraction U) * (v.ofLp ⬝ᵥ v.ofLp)
  rw [hform, hnorm]
  exact killed_rayleigh_bound P U hP hrow hδ hgap x hx

/-- Lemma 8, with the source's constant and any lower bound on the marked fraction. -/
theorem lemma8_killed_block_opNorm_le [Nonempty ι] (P : Matrix ι ι ℝ) (U : Finset ι)
    (hP : P.IsSymm) (hrow : ∀ i, ∑ j, P i j = 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hε : 0 ≤ ε)
    (hmark : ε ≤ markedFraction U)
    (hgap : ∀ y : ι → ℝ, (∑ i, y i) = 0 →
      |y ⬝ᵥ (P *ᵥ y)| ≤ (1 - δ) * (y ⬝ᵥ y)) :
    ‖euclideanOperator (killedBlock P U)‖ ≤ 1 - δ * ε / 2 := by
  refine (killed_block_opNorm_le P U hP hrow hδ hδ₁ hgap).trans ?_
  have hle := mul_le_mul_of_nonneg_left hmark hδ
  have hnonneg := mul_nonneg hδ hε
  linarith

end
end Qatlib.Papers.CommuteTest05.ChainHitting
