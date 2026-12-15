/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.WeightsCore
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelityDefs

/-!
# Trace-distance stability of matrix multiplicative weights

The exact Gibbs history is formed from bounded Hermitian losses. Replacing each Gibbs
iterate by a prepared density matrix costs at most twice the trace distance times that
round's Euclidean operator norm. An additional recording error can vary by round.
The comparison is with any fixed density operator on the same loss history.

This stability estimate applies to the multiplicative weights analysis in
[BrandaoSvore2017], Lemma 8 ([fixed preprint](https://arxiv.org/abs/1609.05537v2)). State preparation and concentration are separate assumptions
when the bound is used to analyze a sampling algorithm.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixWeights.WeightsCore (mmwState matrix_mw_noncommuting_regret)
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceDistance)
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Concepts.MatrixWeights.ApproxGibbs

/-- The real trace pairing of a loss matrix with a state. -/
def tracePayoff {D : ℕ} (M ρ : Operator D) : ℝ := (Matrix.trace (M * ρ)).re

/-- A matrix payoff changes by at most twice its Euclidean operator norm times trace distance. -/
theorem abs_tracePayoff_sub_le {D : ℕ} (M ρ σ : Operator D) :
    |tracePayoff M ρ - tracePayoff M σ| ≤ 2 * ‖M‖ * traceDistance ρ σ := by
  calc
    |tracePayoff M ρ - tracePayoff M σ| =
        |(Matrix.trace (M * (ρ - σ))).re| := by
      simp only [tracePayoff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    _ ≤ ‖Matrix.trace (M * (ρ - σ))‖ := Complex.abs_re_le_norm _
    _ ≤ (M * (ρ - σ)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖M‖ * (ρ - σ).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = 2 * ‖M‖ * traceDistance ρ σ := by
      unfold traceDistance
      ring

/-- Recorded cumulative loss against a fixed density comparator incurs the exact Gibbs regret
bound plus the sum of norm-weighted preparation errors and absolute recording errors.
Only losses within the run need to be Hermitian contractions. -/
theorem approximate_gibbs_regret
    {D T : ℕ} (M ρ : ℕ → Operator D) (z ξ ζ : ℕ → ℝ) (η : ℝ) (σ : Operator D)
    (hD : 0 < D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hM : ∀ t < T, (M t).IsHermitian ∧ ‖M t‖ ≤ 1)
    (hσ : IsDensityOperator σ)
    (hstate : ∀ t < T, traceDistance (ρ t) (mmwState D M η t) ≤ ξ t)
    (hrecord : ∀ t < T, |z t - tracePayoff (M t) (ρ t)| ≤ ζ t) :
    (∑ t ∈ Finset.range T, z t) - (∑ t ∈ Finset.range T, tracePayoff (M t) σ) ≤
      η * T + Real.log D / η + ∑ t ∈ Finset.range T, (2 * ‖M t‖ * ξ t + ζ t) := by
  let L : ℕ → Operator D := fun t => if t < T then M t else 0
  have hL t (ht : t < T) : L t = M t := ite_eq_left ht
  have hbounded t : (L t).IsHermitian ∧ ‖L t‖ ≤ 1 := by
    by_cases ht : t < T
    · simpa only [hL t ht] using hM t ht
    · simp [L, ht, Matrix.isHermitian_zero]
  have hGibbs t (ht : t < T) : mmwState D L η t = mmwState D M η t := by
    have hprefix : (∑ s ∈ Finset.range t, L s) = ∑ s ∈ Finset.range t, M s :=
      Finset.sum_congr rfl fun s hs => hL s ((Finset.mem_range.mp hs).trans ht)
    simp only [mmwState, Qatlib.Concepts.MatrixWeights.WeightsCore.mmwWeight, hprefix]
  have hround t (ht : t ∈ Finset.range T) :
      z t ≤ tracePayoff (L t) (mmwState D L η t) + (2 * ‖M t‖ * ξ t + ζ t) := by
    have ht' := Finset.mem_range.mp ht
    rw [hL t ht', hGibbs t ht']
    have hprep := (abs_tracePayoff_sub_le (M t) (ρ t) (mmwState D M η t)).trans
      (mul_le_mul_of_nonneg_left (hstate t ht') (by positivity : 0 ≤ 2 * ‖M t‖))
    linarith [(abs_le.mp hprep).2, (abs_le.mp (hrecord t ht')).2]
  have hsum := Finset.sum_le_sum hround
  rw [Finset.sum_add_distrib] at hsum
  have hexact := matrix_mw_noncommuting_regret D T L η σ hD hη hη1 hbounded hσ
  change η * (∑ t ∈ Finset.range T, tracePayoff (L t) (mmwState D L η t)) ≤
    η * (∑ t ∈ Finset.range T, tracePayoff (L t) σ) + η^2 * T + Real.log D at hexact
  have hcomparator :
      (∑ t ∈ Finset.range T, tracePayoff (L t) σ) =
        ∑ t ∈ Finset.range T, tracePayoff (M t) σ :=
    Finset.sum_congr rfl fun t ht => by rw [hL t (Finset.mem_range.mp ht)]
  rw [hcomparator] at hexact
  have hlog : η * (Real.log D / η) = Real.log D := by
    field_simp
  apply (mul_le_mul_iff_right₀ hη).mp
  nlinarith only [mul_le_mul_of_nonneg_left hsum hη.le, hexact, hlog]

end Qatlib.Concepts.MatrixWeights.ApproxGibbs
