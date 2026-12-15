/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QDecoding25.MainResults.DecodingModel
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.RankOneTraceNormBound
import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Finite-block bounds for the quantum decoding strong converse

The strong converse in [BlanvillainChaillouxTillich2026], Theorem 6
([arXiv v2, §3.3](https://arxiv.org/html/2509.24796v2#S3.SS3)),
keeps the Fourier coordinates in a typical set. If all codeword states retain mass `m > 0`,
their normalized truncations have overlap `√m` with the original states. The same decoder's
average success can then exceed the typical-subspace dimension divided by the code size by
at most `√(1 - m)`.

The results use finite complex Euclidean coordinates and the positive-semidefinite POVMs of
`Qatlib.Papers.QDecoding25.MainResults.POVM`. The choice and asymptotic size of the typical
set and the tail estimates for particular Fourier noise laws are separate inputs.
-/

namespace Qatlib.Papers.QDecoding25.StrongConverse

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Papers.QDecoding25.MainResults (POVM densityOf povmSuccess)

/-- The trace pairing of two positive semidefinite matrices has nonnegative real part. -/
private theorem trace_mul_re_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * star C) C, ← Matrix.mul_assoc,
    Matrix.star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- Centering an effect at half the identity gives operator norm at most one half. -/
private theorem centered_effect_norm_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (hMc : (1 - M).PosSemidef) :
    ‖M - (1 / 2 : ℂ) • 1‖ ≤ 1 / 2 := by
  let C := M - (1 / 2 : ℂ) • 1
  have hstar : star C = C := by
    simp [C, star_smul, hM.1.star_eq]
  have hcomm : Commute M (1 - M) := (Commute.one_right M).sub_right (Commute.refl M)
  have hprod : 0 ≤ M * (1 - M) := Commute.mul_nonneg hM.nonneg hMc.nonneg hcomm
  have hsquare : (1 / 4 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - star C * C =
      M * (1 - M) := by
    rw [hstar]
    simp only [C, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  have hupper : star C * C ≤ (1 / 4 : ℂ) • 1 := by
    apply Matrix.le_iff.mpr
    rw [hsquare]
    exact hprod.posSemidef
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hupper (star_mul_self_nonneg C)
  have hquarter : ‖(1 / 4 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 / 4 := by
    rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num [norm_div]]
    exact mul_le_of_le_one_right (by norm_num) Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
  have hc := hnorm.trans hquarter
  rw [CStarRing.norm_star_mul_self] at hc
  change ‖C‖ ≤ 1 / 2
  nlinarith [norm_nonneg C]

/-- The centered effect pairs with a matrix difference at half its trace norm. -/
private theorem abs_trace_centered_effect_le {d : ℕ} {M D : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (hMc : (1 - M).PosSemidef) :
    |((M - (1 / 2 : ℂ) • 1) * D).trace.re| ≤ D.traceNorm / 2 := by
  calc
    _ ≤ ‖((M - (1 / 2 : ℂ) • 1) * D).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ((M - (1 / 2 : ℂ) • 1) * D).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖M - (1 / 2 : ℂ) • 1‖ * D.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ (1 / 2 : ℝ) * D.traceNorm :=
      mul_le_mul_of_nonneg_right (centered_effect_norm_le hM hMc) (Matrix.traceNorm_nonneg _)
    _ = D.traceNorm / 2 := by ring

/-- Decomposing the difference into two rank-one terms bounds the pure-state trace distance
by the square root of one minus the squared real overlap. -/
private theorem pure_trace_distance_le_re_inner {d : ℕ} (u v : QState (Fin d))
    (hu : Normalized u) (hv : Normalized v) :
    (outerProduct u - outerProduct v).traceNorm / 2 ≤ Real.sqrt (1 - (Inner u v).re ^ 2) := by
  have huN : (∑ i, Complex.normSq (u i)) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Normalized] using hu
  have hvN : (∑ i, Complex.normSq (v i)) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq, Normalized] using hv
  have hcross (i : Fin d) :
      (u i * (starRingEnd ℂ) (v i)).re = ((starRingEnd ℂ) (u i) * v i).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hplus : (∑ i, Complex.normSq ((u + v) i)) = 2 + 2 * (Inner u v).re := by
    simp only [Pi.add_apply, Complex.normSq_add]
    simp_rw [hcross]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      huN, hvN, ← Complex.re_sum, ← inner_apply]
    ring
  have hminus : (∑ i, Complex.normSq ((u - v) i)) = 2 - 2 * (Inner u v).re := by
    simp only [Pi.sub_apply, Complex.normSq_sub]
    simp_rw [hcross]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      huN, hvN, ← Complex.re_sum, ← inner_apply]
    ring
  let A := Matrix.vecMulVec (u + v) (star (u - v))
  let B := Matrix.vecMulVec (u - v) (star (u + v))
  have hAB : outerProduct u - outerProduct v = (1 / 2 : ℂ) • (A + B) := by
    ext i j
    simp only [A, B, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      outerProduct_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply,
      Pi.star_apply, star_sub, star_add, smul_eq_mul, Complex.star_def]
    ring
  have hA := Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_rankOne_le (u + v) (u - v)
  have hB := Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_rankOne_le (u - v) (u + v)
  rw [hplus, hminus] at hA
  rw [hplus, hminus, mul_comm (2 - _)] at hB
  have ht := Matrix.traceNorm_add_le A B
  have htr : (outerProduct u - outerProduct v).traceNorm ≤
      Real.sqrt ((2 + 2 * (Inner u v).re) * (2 - 2 * (Inner u v).re)) := by
    rw [hAB, Matrix.traceNorm_smul]
    norm_num
    change (1 / 2 : ℝ) * (A + B).traceNorm ≤ _
    change A.traceNorm ≤ _ at hA
    change B.traceNorm ≤ _ at hB
    linarith
  have hprod : (2 + 2 * (Inner u v).re) * (2 - 2 * (Inner u v).re) =
      4 * (1 - (Inner u v).re ^ 2) := by ring
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hprod, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at htr
  norm_num [h4] at htr
  linarith

/-- Keep the coordinates in `S` and divide their amplitudes by the square root of
their total Born mass. -/
noncomputable def normalizedTruncation {I : Type*} [DecidableEq I]
    (S : Finset I) (v : QState I) : QState I :=
  fun i => if i ∈ S then ((Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2))⁻¹ : ℝ) • v i else 0

/-- The normalized truncation has Euclidean norm one and its complex overlap with the
original state is the nonnegative square root of the retained mass, as in Lemma 8. -/
theorem normalized_truncation_inner {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (v : QState I) {m : ℝ} (hm : 0 < m)
    (hmass : ∑ j ∈ S, ‖v j‖ ^ 2 = m) :
    Normalized (normalizedTruncation S v) ∧
      Inner v (normalizedTruncation S v) = (Real.sqrt m : ℂ) := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hscale : (Real.sqrt m)⁻¹ * m = Real.sqrt m := calc
    _ = (Real.sqrt m)⁻¹ * Real.sqrt m ^ 2 := congrArg ((Real.sqrt m)⁻¹ * ·) hs2.symm
    _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  constructor
  · change (∑ j, ‖normalizedTruncation S v j‖ ^ 2) = 1
    simp only [normalizedTruncation, hmass, apply_ite norm, norm_zero, ite_pow, zero_pow
      (by decide : 2 ≠ 0), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), mul_pow]
    rw [Finset.sum_ite_mem_eq, ← Finset.mul_sum, hmass, inv_pow, hs2, inv_mul_cancel₀ hm.ne']
  · rw [inner_apply]
    simp only [normalizedTruncation, hmass, mul_ite, mul_zero, Complex.real_smul]
    rw [Finset.sum_ite_mem_eq]
    have hterm (j : I) :
        (starRingEnd ℂ) (v j) * ((((Real.sqrt m)⁻¹ : ℝ) : ℂ) * v j) =
          (((Real.sqrt m)⁻¹ * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Complex.ofReal_sum, ← Finset.mul_sum,
      hmass, hscale]

/-- The paper's density operator is the Qatlib outer product in the same coordinates. -/
private theorem density_eq_outer {d : ℕ} (v : QState (Fin d)) :
    densityOf v = outerProduct v := by
  ext i j
  rfl

/-- With one overlap error bound shared by all labels, changing the input states of a fixed
POVM changes average success by at most that bound. This is Lemma 10 with a uniform upper
bound in place of the finite maximum. -/
theorem povm_success_perturbation {ι : Type*} [Fintype ι] {d : ℕ}
    (M : POVM ι d) (v w : ι → QState (Fin d))
    (hv : ∀ c, Normalized (v c)) (hw : ∀ c, Normalized (w c)) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ c, Real.sqrt (1 - ‖Inner (v c) (w c)‖ ^ 2) ≤ ε) :
    |povmSuccess M v - povmSuccess M w| ≤ ε := by
  classical
  have hterm (c : ι) :
      |(M.op c * densityOf (v c)).trace.re - (M.op c * densityOf (w c)).trace.re| ≤ ε := by
    let Δ := densityOf (v c) - densityOf (w c)
    have hc : (1 - M.op c).PosSemidef := by
      rw [← M.total, ← Finset.sum_erase_add _ _ (Finset.mem_univ c), add_sub_cancel_right]
      exact Matrix.posSemidef_sum _ fun j _ => M.pos j
    have htr : Δ.trace = 0 := by
      simp only [Δ, Matrix.trace_sub, density_eq_outer,
        (outerProduct_density (hv c)).2, (outerProduct_density (hw c)).2, sub_self]
    have hcenter :
        ((M.op c - (1 / 2 : ℂ) • 1) * Δ).trace.re =
          (M.op c * densityOf (v c)).trace.re - (M.op c * densityOf (w c)).trace.re := by
      rw [sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
        htr, smul_zero, sub_zero]
      simp only [Δ, mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [← hcenter]
    refine (abs_trace_centered_effect_le (D := Δ) (M.pos c) hc).trans ?_
    obtain ⟨z, hz, halign⟩ := Complex.exists_norm_eq_mul_self (Inner (v c) (w c))
    have hunit : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have houter : outerProduct (z • w c) = outerProduct (w c) := by
      ext i j
      change (z * w c i) * star (z * w c j) = w c i * star (w c j)
      rw [star_mul]
      calc
        _ = (z * star z) * (w c i * star (w c j)) := by ring
        _ = _ := by rw [hunit, one_mul]
    have hnorm : Normalized (z • w c) := by
      simpa only [Normalized, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hz, one_pow,
        one_mul] using hw c
    have hi : Inner (v c) (z • w c) = (‖Inner (v c) (w c)‖ : ℂ) := by
      rw [halign, inner_apply, inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hb := pure_trace_distance_le_re_inner (v c) (z • w c) (hv c) hnorm
    rw [houter, hi, Complex.ofReal_re, ← density_eq_outer, ← density_eq_outer] at hb
    exact hb.trans (hclose c)
  by_cases hι : Fintype.card ι = 0
  · simp [povmSuccess, hι, hε]
  · unfold povmSuccess
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    calc
      _ ≤ (1 / (Fintype.card ι : ℝ)) * ∑ _c : ι, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hterm c) (by positivity)
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- For any finite POVM faced with unit states in the range of one orthogonal projector,
average success is at most the trace of that projector divided by the number of labels.
This is the subspace form of Lemma 9. -/
theorem povm_success_le_projection_rank {ι : Type*} [Fintype ι] {d : ℕ}
    (M : POVM ι d) (v : ι → QState (Fin d)) (hv : ∀ c, Normalized (v c))
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.IsHermitian) (hPP : P * P = P)
    (hfix : ∀ c, P *ᵥ v c = v c) :
    povmSuccess M v ≤ P.trace.re / (Fintype.card ι : ℝ) := by
  have hterm (c : ι) :
      (M.op c * densityOf (v c)).trace.re ≤ (M.op c * P).trace.re := by
    let A := outerProduct (v c)
    have hA : A.IsHermitian := outerProduct_isHermitian _
    have hfixA (B : Matrix (Fin d) (Fin d) ℂ) (hB : B *ᵥ v c = v c) :
        B * A = A := by
      change B * Matrix.vecMulVec (v c) (star (v c)) = Matrix.vecMulVec (v c) (star (v c))
      rw [Matrix.mul_vecMulVec, hB]
    have hPA := hfixA P (hfix c)
    have hAP : A * P = A := by
      have h := congrArg Matrix.conjTranspose hPA
      simpa only [Matrix.conjTranspose_mul, hP.eq, hA.eq] using h
    have hAA : A * A = A := hfixA A (by
      rw [Qatlib.Foundations.PureStateMath.Reflection.outerProduct_mulVec,
        (normalized_iff_inner_self _).mp (hv c), one_smul])
    have hD : (P - A).PosSemidef := by
      simpa only [Matrix.conjTranspose_sub, hP.eq, hA.eq, sub_mul, mul_sub, hPA, hAP,
        hAA, hPP, sub_self, sub_zero] using Matrix.posSemidef_conjTranspose_mul_self (P - A)
    have h := trace_mul_re_nonneg (M.pos c) hD
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at h
    rw [density_eq_outer]
    exact sub_nonneg.mp h
  have hsum : (∑ c, (M.op c * P).trace.re) = P.trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, M.total, one_mul]
  calc
    povmSuccess M v ≤ (1 / (Fintype.card ι : ℝ)) * ∑ c, (M.op c * P).trace.re :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hterm c) (by positivity)
    _ = _ := by rw [hsum, one_div, div_eq_mul_inv, mul_comm]

/-- If a fixed set of Fourier coordinates retains mass `m > 0` for every codeword,
any POVM's average decoding success is at most `|S| / |C| + √(1 - m)`. This is the
finite-block estimate in the proof of Theorem 6. -/
theorem povm_success_le_typical_card_add_sqrt_defect {ι : Type*} [Fintype ι] {d : ℕ}
    (M : POVM ι d) (v : ι → QState (Fin d)) (hv : ∀ c, Normalized (v c))
    (S : Finset (Fin d)) {m : ℝ} (hm : 0 < m)
    (hmass : ∀ c, ∑ j ∈ S, ‖v c j‖ ^ 2 = m) :
    povmSuccess M v ≤ (S.card : ℝ) / (Fintype.card ι : ℝ) + Real.sqrt (1 - m) := by
  let w (c : ι) := normalizedTruncation S (v c)
  have htrunc (c : ι) := normalized_truncation_inner S (v c) hm (hmass c)
  have hclose := povm_success_perturbation M v w hv (fun c => (htrunc c).1)
    (Real.sqrt_nonneg (1 - m)) (fun c => by
      change Real.sqrt (1 - ‖Inner (v c) (normalizedTruncation S (v c))‖ ^ 2) ≤ _
      rw [(htrunc c).2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg m),
        Real.sq_sqrt hm.le])
  let P : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i => if i ∈ S then 1 else 0
  have hP : P.IsHermitian := by
    simp only [Matrix.IsHermitian, P, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [Pi.star_apply, hi]
  have hPP : P * P = P := by
    simp only [P, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have hfix (c : ι) : P *ᵥ w c = w c := by
    funext i
    simp only [P, Matrix.mulVec_diagonal]
    by_cases hi : i ∈ S <;> simp [hi, w, normalizedTruncation]
  have htrace : P.trace.re = S.card := by
    simp only [P, Matrix.trace_diagonal, Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul,
      mul_one, Complex.natCast_re]
  have hdim := povm_success_le_projection_rank M w (fun c => (htrunc c).1) P hP hPP hfix
  rw [htrace] at hdim
  linarith [(abs_le.mp hclose).2]

/-- If every retained Fourier coordinate has Born mass at least `A > 0`,
the dimension term in the finite-block converse is bounded by `1 / (A |C|)`.
The common retained mass may depend on the block, and the bound applies to every POVM. -/
theorem povm_success_le_inv_typical_weight_add_sqrt_defect {ι : Type*} [Fintype ι]
    [Nonempty ι] {d : ℕ} (M : POVM ι d) (v : ι → QState (Fin d))
    (hv : ∀ c, Normalized (v c)) (S : Finset (Fin d)) {m A : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hmass : ∀ c, ∑ j ∈ S, ‖v c j‖ ^ 2 = m)
    (hweight : ∀ c j, j ∈ S → A ≤ ‖v c j‖ ^ 2) :
    povmSuccess M v ≤ 1 / (A * (Fintype.card ι : ℝ)) + Real.sqrt (1 - m) := by
  obtain ⟨c⟩ := ‹Nonempty ι›
  have hsum : (S.card : ℝ) * A ≤ (∑ j ∈ S, ‖v c j‖ ^ 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j hj => hweight c j hj : (∑ _j ∈ S, A) ≤ _)
  have hmass_le : (∑ j ∈ S, ‖v c j‖ ^ 2) ≤ 1 := by
    have hnorm : (∑ j, ‖v c j‖ ^ 2) = 1 := hv c
    rw [← hnorm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => sq_nonneg ‖v c j‖)
  have hcard : (S.card : ℝ) ≤ 1 / A := (le_div_iff₀ hA).2 (hsum.trans hmass_le)
  have hquot := div_le_div_of_nonneg_right hcard
    (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  rw [div_div] at hquot
  exact (povm_success_le_typical_card_add_sqrt_defect M v hv S hm hmass).trans
    (add_le_add_left hquot _)

end Qatlib.Papers.QDecoding25.StrongConverse
