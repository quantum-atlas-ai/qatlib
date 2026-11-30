/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FluidDynamics26.MainResults.FidelityMetric.SourceFidelityMetricCore
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

/-!
# Pure-state distinguishability and copy bounds

For normalized finite-dimensional states we compute the trace distance from their
overlap, compare it with phase-invariant Euclidean distance, and bound the growth of
trace distance under tensor powers. These bounds and channel contractivity give the
two-input copy lower bound and its application to families with uniform separation.
The separation estimates for the fluid equations and the encodings of their fields
are external to this module.

See [AmeriCarolanChildsKrovi2026], Lemmas 3, 4 and 10 and Theorems 15, 24 and 25,
[arXiv:2603.12161v1](https://arxiv.org/abs/2603.12161v1).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.FluidDynamics26.MainResults

open Qatlib.Papers.FluidDynamics26.MainResults
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.AdaptiveCP.BranchTrace (QuantumChannel)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The product of two rank-one operators contracts the middle pair to their inner product. -/
private theorem rank_one_mul (a b c d : QState I) :
    vecMulVec a (star b) * vecMulVec c (star d) =
      Inner b c • vecMulVec a (star d) := by
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Qatlib.Foundations.PureStateMath.Inner]
  ring

omit [DecidableEq I] in
/-- The trace of a rank-one operator is the inner product of its defining vectors in reverse order. -/
private theorem rank_one_trace (a b : QState I) :
    (vecMulVec a (star b)).trace = Inner b a := by
  change (vecMulVec a (star b)).trace = star b ⬝ᵥ a
  exact (Matrix.trace_vecMulVec _ _).trans (dotProduct_comm _ _)

/-- The trace distance of normalized pure states is the square root of one minus the squared
absolute overlap. The calculation uses the positive square root in the matrix trace norm. -/
theorem pure_trace_distance_eq (u v : QState I) (hu : Normalized u) (hv : Normalized v) :
    traceDistanceG (outerProduct u) (outerProduct v) =
      Real.sqrt (1 - ‖Inner u v‖ ^ 2) := by
  let P := outerProduct u
  let Q := outerProduct v
  let H := P - Q
  let s : ℝ := 1 - ‖Inner u v‖ ^ 2
  have hs : 0 ≤ s := by
    dsimp [s]
    have hle := norm_inner_le_one hu hv
    nlinarith [mul_nonneg (norm_nonneg (Inner u v)) (sub_nonneg.mpr hle)]
  have hH : Hᴴ = H := (outerProduct_isHermitian u).sub (outerProduct_isHermitian v)
  have hP : P * P = P := (isOrthogonalProjector_outerProduct hu).1
  have hQ : Q * Q = Q := (isOrthogonalProjector_outerProduct hv).1
  have hconj : Inner v u = (starRingEnd ℂ) (Inner u v) := inner_conj_symm v u
  have huv : Inner u v * Inner v u = (‖Inner u v‖ ^ 2 : ℝ) := by
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hPQP : P * Q * P = ((‖Inner u v‖ ^ 2 : ℝ) : ℂ) • P := by
    change (vecMulVec u (star u) * vecMulVec v (star v)) * vecMulVec u (star u) =
      _ • vecMulVec u (star u)
    rw [rank_one_mul, smul_mul_assoc, rank_one_mul, smul_smul, huv]
  have hQPQ : Q * P * Q = ((‖Inner u v‖ ^ 2 : ℝ) : ℂ) • Q := by
    change (vecMulVec v (star v) * vecMulVec u (star u)) * vecMulVec v (star v) =
      _ • vecMulVec v (star v)
    rw [rank_one_mul, smul_mul_assoc, rank_one_mul, smul_smul, mul_comm (Inner v u), huv]
  have hcube : H * H * H = (s : ℂ) • H := by
    calc
      H * H * H = P * P * P - P * P * Q - P * Q * P + P * Q * Q -
          Q * P * P + Q * P * Q + Q * Q * P - Q * Q * Q := by
            dsimp [H]
            noncomm_ring
      _ = (s : ℂ) • H := by
        rw [hPQP, hQPQ, hP, hQ, hP, hQ, Matrix.mul_assoc P Q Q, hQ,
          Matrix.mul_assoc Q P P, hP]
        simp only [s, H, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
        abel
  have htracePQ : (P * Q).trace = (‖Inner u v‖ ^ 2 : ℝ) := by
    change (vecMulVec u (star u) * vecMulVec v (star v)).trace = _
    rw [rank_one_mul, Matrix.trace_smul, rank_one_trace, smul_eq_mul, huv]
  have htrace : (H * H).trace = (2 * s : ℝ) := by
    dsimp [H]
    rw [sub_mul, mul_sub, mul_sub, hP, hQ, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm Q P, htracePQ]
    change (outerProduct u).trace - _ - (_ - (outerProduct v).trace) = _
    rw [trace_outerProduct, trace_outerProduct, show (∑ i, ‖u i‖ ^ 2) = 1 from hu,
      show (∑ i, ‖v i‖ ^ 2) = 1 from hv]
    push_cast [s]
    ring
  have hpos : 0 ≤ H * H := by
    simpa only [hH] using (Matrix.posSemidef_conjTranspose_mul_self H).nonneg
  let r := Real.sqrt s
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = s := Real.sq_sqrt hs
  change (RCLike.re (CFC.sqrt (Hᴴ * H)).trace : ℝ) / 2 = r
  rw [hH]
  by_cases hz : r = 0
  · have hs0 : s = 0 := by simpa [hz] using hrsq.symm
    have hzero : (H * H) * (H * H) = 0 := by
      rw [← Matrix.mul_assoc, hcube, hs0]
      simp
    have hsqzero : H * H = 0 := by
      rw [← CFC.sqrt_mul_self (H * H) hpos, hzero, CFC.sqrt_zero]
    simp [hsqzero, hz]
  · have hscaled : 0 ≤ ((r⁻¹ : ℝ) : ℂ) • (H * H) :=
      ((Matrix.nonneg_iff_posSemidef.mp hpos).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr hr))).nonneg
    have hsqrt : CFC.sqrt (H * H) = ((r⁻¹ : ℝ) : ℂ) • (H * H) := by
      apply (CFC.sqrt_eq_iff _ _ hpos hscaled).mpr
      rw [smul_mul_smul_comm, ← Matrix.mul_assoc, hcube, smul_mul_assoc, smul_smul]
      have hc : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
        exact_mod_cast (show r⁻¹ * r⁻¹ * s = 1 by rw [← hrsq]; field_simp [hz])
      rw [hc, one_smul]
    rw [hsqrt, Matrix.trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul]
    change r⁻¹ * (2 * s) / 2 = r
    rw [← hrsq]
    field_simp [hz]

/-- For normalized states, phase-invariant Euclidean distance divided by `√2` is a lower bound
on trace distance, and Euclidean distance itself is an upper bound ([AmeriCarolanChildsKrovi2026],
Lemma 3). -/
theorem pure_distance_comparison (u v : QState I) (hu : Normalized u) (hv : Normalized v) :
    pureDistance u v / Real.sqrt 2 ≤ traceDistanceG (outerProduct u) (outerProduct v) ∧
      traceDistanceG (outerProduct u) (outerProduct v) ≤ pureDistance u v := by
  rw [pure_trace_distance_eq u v hu hv, pureDistance]
  have hle := norm_inner_le_one hu hv
  have hnonneg := norm_nonneg (Inner u v)
  constructor
  · rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hle)]
  · apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (1 - ‖Inner u v‖)]

/-- The amplitude vector of `k` identical copies, in a finite basis indexed by words of
length `k` over the original basis. The empty word gives the scalar state for zero copies. -/
def tensorCopies {n : ℕ} (k : ℕ) (u : QState (Fin n)) : QState (Fin (n ^ k)) :=
  fun j => ∏ i, u ((Fintype.equivFinOfCardEq
    (show Fintype.card (Fin k → Fin n) = n ^ k by simp)).symm j i)

/-- The overlap of identical tensor powers is the corresponding power of the single-copy overlap. -/
theorem inner_tensor_copies {n : ℕ} (k : ℕ) (u v : QState (Fin n)) :
    Inner (tensorCopies k u) (tensorCopies k v) = Inner u v ^ k := by
  let e : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  simp only [inner_apply, tensorCopies, map_prod, ← Finset.prod_mul_distrib]
  let f (a : Fin k → Fin n) := ∏ i, (starRingEnd ℂ) (u (a i)) * v (a i)
  change (∑ j, f (e.symm j)) = _
  rw [e.symm.sum_comp f]
  dsimp only [f]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin n) => (starRingEnd ℂ) (u i) * v i)]
  simp

/-- The tensor power of a unit vector has unit norm, including the zero-copy state. -/
private theorem normalized_tensor_copies {n : ℕ} (k : ℕ) {u : QState (Fin n)}
    (hu : Normalized u) : Normalized (tensorCopies k u) := by
  rw [normalized_iff_inner_self, inner_tensor_copies, inner_self_eq_one hu, one_pow]

/-- The true trace distance between tensor powers of two pure states grows by at most `√k`
([AmeriCarolanChildsKrovi2026], Lemma 4). -/
theorem tensor_copies_trace_distance_le {n : ℕ} (k : ℕ) (u v : QState (Fin n))
    (hu : Normalized u) (hv : Normalized v) :
    traceDistance (outerProduct (tensorCopies k u)) (outerProduct (tensorCopies k v)) ≤
      Real.sqrt (k : ℝ) * traceDistance (outerProduct u) (outerProduct v) := by
  change traceDistanceG _ _ ≤ _ * traceDistanceG _ _
  rw [pure_trace_distance_eq _ _ (normalized_tensor_copies k hu) (normalized_tensor_copies k hv),
    pure_trace_distance_eq u v hu hv, inner_tensor_copies, norm_pow, pow_right_comm _ k 2,
    ← Real.sqrt_mul (Nat.cast_nonneg k)]
  apply Real.sqrt_le_sqrt
  let x := ‖Inner u v‖ ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx1 : x ≤ 1 := by
    simpa [x] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_one hu hv) 2
  change 1 - x ^ k ≤ (k : ℝ) * (1 - x)
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
    simp only [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hx1)]

/-- If `δ` is strictly smaller than half the target trace distance, a channel with trace error
at most `δ` on both inputs requires at least the squared ratio of the remaining target
separation to the positive single-copy separation ([AmeriCarolanChildsKrovi2026], Lemma 10). -/
theorem channel_copy_lower_bound {n m : ℕ} (k : ℕ) (A : QuantumChannel (n ^ k) m)
    {u v : QState (Fin n)} (hu : Normalized u) (hv : Normalized v)
    (ρ σ : Matrix (Fin m) (Fin m) ℂ) {δ : ℝ}
    (hinput : 0 < traceDistance (outerProduct u) (outerProduct v))
    (hδ : δ < traceDistance ρ σ / 2)
    (hρ : traceDistance (A.map (outerProduct (tensorCopies k u))) ρ ≤ δ)
    (hσ : traceDistance (A.map (outerProduct (tensorCopies k v))) σ ≤ δ) :
    ((traceDistance ρ σ - 2 * δ) / traceDistance (outerProduct u) (outerProduct v)) ^ 2 ≤
      (k : ℝ) := by
  let X := A.map (outerProduct (tensorCopies k u))
  let Y := A.map (outerProduct (tensorCopies k v))
  have triangle (a b c : Matrix (Fin m) (Fin m) ℂ) :
      traceDistance a c ≤ traceDistance a b + traceDistance b c := by
    unfold traceDistance
    rw [show a - c = (a - b) + (b - c) by abel]
    linarith [Matrix.traceNorm_add_le (a - b) (b - c)]
  have hsym : traceDistance ρ X = traceDistance X ρ := by
    unfold traceDistance
    rw [← Matrix.traceNorm_neg (X - ρ), neg_sub]
  have hcontract := traceDistance_channel_le A
    (isDensityOperator_outerProduct (normalized_tensor_copies k hu))
    (isDensityOperator_outerProduct (normalized_tensor_copies k hv))
  have hcopies := tensor_copies_trace_distance_le k u v hu hv
  apply lemma10_copy_lower_bound k hinput hδ
  linarith [triangle ρ X σ, triangle X Y σ]

/-- Uniform input and target separation estimates give a uniform squared-ratio copy lower bound.
The constants depend only on the separation prefactors. For input scale `1 / T` and unit target
scale this gives the conditional quadratic bound of [AmeriCarolanChildsKrovi2026], Theorem 15.
For exponentially increasing target-to-input scale ratios it gives the copy bound used in
Theorems 24 and 25, at an error tolerance proportional to the target scale. -/
theorem uniform_copy_lower_bound_of_separation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ {n m : ℕ} (k : ℕ) (A : QuantumChannel (n ^ k) m)
        {u v : QState (Fin n)}, Normalized u → Normalized v →
        ∀ (ρ σ : Matrix (Fin m) (Fin m) ℂ) {inputScale targetScale δ : ℝ},
          0 < inputScale → 0 < targetScale →
          0 < traceDistance (outerProduct u) (outerProduct v) →
          traceDistance (outerProduct u) (outerProduct v) ≤ a * inputScale →
          b * targetScale ≤ traceDistance ρ σ →
          δ ≤ ε * targetScale →
          traceDistance (A.map (outerProduct (tensorCopies k u))) ρ ≤ δ →
          traceDistance (A.map (outerProduct (tensorCopies k v))) σ ≤ δ →
          c * (targetScale / inputScale) ^ 2 ≤ (k : ℝ) := by
  refine ⟨(b / (2 * a)) ^ 2, b / 4, by positivity, by positivity, ?_⟩
  intro n m k A u v hu hv ρ σ inputScale targetScale δ hi ht hinput hsmall hlarge hδ hρ hσ
  have hmargin : (b / 2) * targetScale ≤ traceDistance ρ σ - 2 * δ := by linarith
  have hhalf : δ < traceDistance ρ σ / 2 := by
    linarith [mul_pos (div_pos hb (by norm_num : (0 : ℝ) < 2)) ht]
  have hratio : (b / (2 * a)) * (targetScale / inputScale) ≤
      (traceDistance ρ σ - 2 * δ) / traceDistance (outerProduct u) (outerProduct v) := by
    apply (le_div_iff₀ hinput).2
    calc
      _ ≤ ((b / (2 * a)) * (targetScale / inputScale)) * (a * inputScale) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (b / 2) * targetScale := by field_simp [ha.ne', hi.ne']
      _ ≤ _ := hmargin
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hratio 2).trans
    (channel_copy_lower_bound k A hu hv ρ σ hinput hhalf hρ hσ)

end Qatlib.Papers.FluidDynamics26.MainResults
