/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QShannonWilde11.MainResults.FidelityMetric.ProvedMath
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Qatlib.Papers.HiddenNonlin07.MainResults.LevelSetFidelity
import QuantumInfo.Channels.Dual

@[expose] public section

/-!
# Gentle effects on finite-dimensional quantum states

[Wilde2017], Lemmas 9.4.2 and 9.4.3, use the actual Schatten one-norm to bound
the disturbance caused by applying the positive square root of an effect. The
output of the effect remains subnormalized. Averaging the squared bound yields
the ensemble version without any individual success threshold.

<https://arxiv.org/pdf/1106.1445v8#page=278>
-/

namespace Qatlib.Papers.QShannonWilde11.MainResults.FidelityMetric

open Matrix
open Qatlib.Papers.HiddenNonlin07.MainResults.LevelSetFidelity (traceNorm_mul_sq_le_gram_trace)
open Qatlib.Papers.QShannonWilde11.MainResults.Model (Dens IsEffect)
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option autoImplicit false
set_option warningAsError true

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable local instance gentleMatrixCStar : CStarAlgebra (Matrix I I ℂ) where

/-- In a positive state, the real trace of an operator product is monotone in the effect. -/
private theorem trace_mul_re_le (A B : Matrix I I ℂ) (h : A ≤ B) (ρ : Dens I) :
    (A * ρ.val).trace.re ≤ (B * ρ.val).trace.re := by
  have hpos : (B - A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have htrace := (RCLike.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg hpos ρ.property.1)).1
  change 0 ≤ ((B - A) * ρ.val).trace.re at htrace
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at htrace
  exact sub_nonneg.mp htrace

/-- The squared disturbance from a gentle effect is at most four times its failure probability.
This is the pointwise estimate used in [Wilde2017], Eq. (9.212). -/
theorem gentle_operator_sq (ρ : Dens I) (E : Matrix I I ℂ) (hE : IsEffect E) :
    (ρ.val - CFC.sqrt E * ρ.val * CFC.sqrt E).traceNorm ^ 2 ≤
      4 * (1 - (E * ρ.val).trace.re) := by
  let S := CFC.sqrt E
  let R := CFC.sqrt ρ.val
  let D : Matrix I I ℂ := 1 - S
  have hEone : E ≤ 1 := sub_nonneg.mp hE.2.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).1
  have hR : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.val)).1
  have hD : Dᴴ = D := by simp [D, hS]
  have hSS : S * S = E := CFC.sqrt_mul_sqrt_self E hE.1.nonneg
  have hRR : R * R = ρ.val := CFC.sqrt_mul_sqrt_self ρ.val ρ.property.1.nonneg
  have hES : E ≤ S := CStarAlgebra.self_le_sqrt_of_nonneg_of_norm_le_one hE.1.nonneg
    ((CStarAlgebra.norm_le_one_iff_of_nonneg E hE.1.nonneg).mpr hEone)
  have hDsq : D * D ≤ 1 - E := by
    have h : (1 - E) - D * D = (S - E) + (S - E) := by
      rw [← hSS]
      dsimp [D]
      noncomm_ring
    exact sub_nonneg.mp (h ▸ add_nonneg (sub_nonneg.mpr hES) (sub_nonneg.mpr hES))
  let failure : ℝ := 1 - (E * ρ.val).trace.re
  have hfailure : 0 ≤ failure := by
    have h := trace_mul_re_le E 1 hEone ρ
    simpa [failure, ρ.property.2, sub_nonneg] using h
  have hgram (A : Matrix I I ℂ) (hA : Aᴴ = A) :
      (((A * R)ᴴ * (A * R)).trace).re = ((A * A) * ρ.val).trace.re := by
    simp only [Matrix.conjTranspose_mul, hR, hA]
    have h : (R * A) * (A * R) = R * ((A * A) * R) := by simp only [Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm R, Matrix.mul_assoc, hRR]
  have hgramD : (((D * R)ᴴ * (D * R)).trace).re ≤ failure := by
    rw [hgram D hD]
    refine (trace_mul_re_le (D * D) (1 - E) hDsq ρ).trans_eq ?_
    simp [failure, Matrix.sub_mul, Matrix.trace_sub, ρ.property.2]
  have hgramD' : (((R * D)ᴴ * (R * D)).trace).re ≤ failure := by
    simpa only [Matrix.conjTranspose_mul, hR, hD, Matrix.trace_mul_comm (R * D) (D * R)]
      using hgramD
  have hgramS : (((S * R)ᴴ * (S * R)).trace).re ≤ 1 := by
    rw [hgram S hS, hSS]
    simpa [ρ.property.2] using trace_mul_re_le E 1 hEone ρ
  have hgramR : ((Rᴴ * R).trace).re = 1 := by rw [hR, hRR, ρ.property.2, Complex.one_re]
  have ha := traceNorm_mul_sq_le_gram_trace (D * R) R
  rw [hgramR, mul_one] at ha
  have hb := traceNorm_mul_sq_le_gram_trace (S * R) (R * D)
  have hgramD'nonneg : 0 ≤ (((R * D)ᴴ * (R * D)).trace).re := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (R * D)).trace_nonneg
    exact (RCLike.nonneg_iff.mp h).1
  have hleft := Real.le_sqrt_of_sq_le (ha.trans hgramD)
  have hright := Real.le_sqrt_of_sq_le (hb.trans
    ((mul_le_mul_of_nonneg_right hgramS hgramD'nonneg).trans (by simpa using hgramD')))
  have hsplit : ρ.val - S * ρ.val * S = (D * R) * R + (S * R) * (R * D) := by
    rw [← Matrix.mul_assoc (S * R) R D, Matrix.mul_assoc S R R, Matrix.mul_assoc D R R, hRR]
    dsimp [D]
    noncomm_ring
  change (ρ.val - S * ρ.val * S).traceNorm ^ 2 ≤ 4 * failure
  rw [hsplit]
  have hnorm := (Matrix.traceNorm_add_le ((D * R) * R) ((S * R) * (R * D))).trans
    (add_le_add hleft hright)
  calc
    _ ≤ (Real.sqrt failure + Real.sqrt failure) ^ 2 :=
      pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hnorm 2
    _ = 4 * failure := by
      rw [← two_mul, mul_pow, Real.sq_sqrt hfailure]
      norm_num

/-- Wilde's gentle operator lemma for a positive effect with success probability at least
`1 - ε`, without normalizing the output ([Wilde2017], Lemma 9.4.2). -/
theorem gentle_operator (ρ : Dens I) (E : Matrix I I ℂ) (hE : IsEffect E)
    (ε : ℝ) (hε : 1 - ε ≤ (E * ρ.val).trace.re) :
    (ρ.val - CFC.sqrt E * ρ.val * CFC.sqrt E).traceNorm ≤ 2 * Real.sqrt ε := by
  have h := gentle_operator_sq ρ E hE
  have hfail : 1 - (E * ρ.val).trace.re ≤ ε := by linarith
  have hb : (ρ.val - CFC.sqrt E * ρ.val * CFC.sqrt E).traceNorm ^ 2 ≤ 4 * ε := by linarith
  calc
    _ ≤ Real.sqrt (4 * ε) := Real.le_sqrt_of_sq_le hb
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The probability-weighted trace-norm disturbance of a finite ensemble obeys
the gentle bound when the effect succeeds on its average state with probability
at least `1 - ε` ([Wilde2017], Lemma 9.4.3). -/
theorem gentle_ensemble {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (ρ : X → Dens I) (E : Matrix I I ℂ) (hE : IsEffect E)
    (ε : ℝ) (hε : 1 - ε ≤ (E * (∑ x, (p x : ℂ) • (ρ x).val)).trace.re) :
    ∑ x, p x * ((ρ x).val - CFC.sqrt E * (ρ x).val * CFC.sqrt E).traceNorm ≤
      2 * Real.sqrt ε := by
  let disturbance (x : X) := ((ρ x).val - CFC.sqrt E * (ρ x).val * CFC.sqrt E).traceNorm
  let pass (x : X) := (E * (ρ x).val).trace.re
  have hpass : 1 - ε ≤ ∑ x, p x * pass x := by
    simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, pass] using hε
  have hjensen : (∑ x, p x * disturbance x) ^ 2 ≤ ∑ x, p x * disturbance x ^ 2 := by
    simpa only [smul_eq_mul] using
      (convexOn_pow (𝕜 := ℝ) 2).map_sum_le (t := Finset.univ) (w := p) (p := disturbance)
        (fun x _ => hp x) hsum (fun x _ => Matrix.traceNorm_nonneg _)
  have htotal : (∑ x, p x * disturbance x) ^ 2 ≤ 4 * ε := by
    calc
      _ ≤ ∑ x, p x * disturbance x ^ 2 := hjensen
      _ ≤ ∑ x, p x * (4 * (1 - pass x)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (gentle_operator_sq (ρ x) E hE) (hp x)
      _ = 4 * (1 - ∑ x, p x * pass x) := by
        calc
          _ = ∑ x, 4 * (p x - p x * pass x) := Finset.sum_congr rfl fun x _ => by ring
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
      _ ≤ _ := by linarith
  change (∑ x, p x * disturbance x) ≤ 2 * Real.sqrt ε
  calc
    _ ≤ Real.sqrt (4 * ε) := Real.le_sqrt_of_sq_le htotal
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Qatlib.Papers.QShannonWilde11.MainResults.FidelityMetric
