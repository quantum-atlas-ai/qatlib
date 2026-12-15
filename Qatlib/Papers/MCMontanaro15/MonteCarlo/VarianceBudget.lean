/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PayoffMedian.SignedCenteredQuantumMean
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Accuracy and resources for the signed bounded-variance estimator

[Montanaro2015], Algorithm 3 and Theorem 5, use a pilot draw followed by
amplitude estimation on the positive and negative centered payoffs. Here the
layer count and all trial costs belong to the same estimator. This implementation
uses a common Fourier grid for all layers and has explicit polylogarithmic
overheads in the copy and reflection counts.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open scoped BigOperators

namespace Qatlib.Papers.MCMontanaro15.MonteCarlo

/-- Rounded normalized reciprocal tolerance with room for the minimum layer count. -/
noncomputable def variancePrecisionTarget (σ ε : ℝ) : ℕ :=
  max 16 ⌈8 * σ / ε⌉₊

/-- The minimum supported power-of-two precision at the requested tolerance. -/
noncomputable def varianceLayers (σ ε : ℝ) : ℕ :=
  Nat.clog 2 (variancePrecisionTarget σ ε)

/-- The chosen precision guarantees the source additive-error requirement, and its grid
scale is within a factor of two of the requested integer target. -/
theorem variance_layers_spec (σ ε : ℝ) (hε : 0 < ε) :
    let t := variancePrecisionTarget σ ε
    let k := varianceLayers σ ε
    4 ≤ k ∧ 8 * σ * (1 / 2 : ℝ)^k ≤ ε ∧ 2^k ≤ 2 * t := by
  dsimp only
  let t := variancePrecisionTarget σ ε
  let k := varianceLayers σ ε
  have ht : 16 ≤ t := le_max_left _ _
  have hk : 4 ≤ k := by
    have h := Nat.clog_mono_right 2 ht
    have he : Nat.clog 2 16 = 4 := by decide
    rw [he] at h
    exact h
  have hlo : t ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hu : 2^(k-1) < t := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hpow : 2^k ≤ 2*t := by
    have he : k - 1 + 1 = k := by omega
    rw [← he, pow_succ]
    omega
  have hceil : 8 * σ / ε ≤ (t : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 16 ⌈8 * σ / ε⌉₊))
  have hloR : (t : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast hlo
  have hres : 8 * σ * (1 / 2 : ℝ)^k ≤ ε := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    have h := (div_le_iff₀ hε).mp (hceil.trans hloR)
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm ε] using h)
  exact ⟨hk, hres, hpow⟩

/-- On the requested accuracy range, rounding grows the normalized target by at most 16. -/
theorem variance_precision_target_le (σ ε : ℝ) (hε : 0 < ε) (hεσ : ε ≤ σ) :
    (variancePrecisionTarget σ ε : ℝ) ≤ 16 * (σ / ε) := by
  have hr : 1 ≤ σ / ε := (le_div_iff₀ hε).mpr (by simpa using hεσ)
  have hratio : 8 * σ / ε = 8 * (σ / ε) := mul_div_assoc _ _ _
  rw [variancePrecisionTarget, Nat.cast_max]
  refine max_le (by norm_num; linarith) ?_
  rw [hratio]
  have h := Nat.ceil_lt_add_one (show 0 ≤ 8 * (σ / ε) by positivity)
  linarith

/-- The variance estimator on the recorded layered circuits achieves the requested accuracy
and succeeds with probability at least `2 / 3`. For every pilot outcome, it uses at most
`35(k+2)^2` copies (including the pilot) and `4352 t (k+2)^3` controlled layer reflections.
Each layer preparation contains one invocation of `A`, and each reflected preparation
uses one forward and one inverse invocation. The theorem also counts those accesses. -/
theorem variance_estimator_accuracy_and_resources (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε)
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (j : I) (f : I → ℝ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hv : let μ := ∑ i, BornProb (ApplyGate A (Ket j)) i * f i
      ∑ i, BornProb (ApplyGate A (Ket j)) i * (f i - μ)^2 ≤ σ^2) :
    let t := variancePrecisionTarget σ ε
    let k := varianceLayers σ ε
    let μ := ∑ i, BornProb (ApplyGate A (Ket j)) i * f i
    (∑ ω with |signedMeanEstimate k f σ ω - μ| ≤ ε,
      (signedMeanLaw k A j f σ hA).prob ω) ≥ 2 / 3 ∧
    ∀ x : I, let cost := signedMeanResources k A j x f σ
      cost.sourcePreparations + cost.layerCopies ≤ 35 * (k+2)^2 ∧
      cost.queries = cost.layerInverse ∧
      cost.layerInverse ≤ 4352 * t * (k+2)^3 ∧
      cost.sourcePreparations + cost.layerForward + cost.layerInverse
        ≤ 8705 * t * (k+2)^3 := by
  dsimp only
  let t := variancePrecisionTarget σ ε
  let k := varianceLayers σ ε
  obtain ⟨hk, hprec, hpow⟩ := variance_layers_spec σ ε hε
  refine ⟨?_, ?_⟩
  · have hmain := signed_centered_same_program_mean_guarantee I k A j f σ hA hk hσ hv
    refine hmain.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro ω hω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.trans hprec⟩
    · exact fun ω _ _ => (signedMeanLaw k A j f σ hA).nonneg ω
  · intro x
    rw [signed_centered_full_resources]
    dsimp only
    let q := (k+2)*(2*layerRepetitions k+1)
    have ht : 16 ≤ t := le_max_left _ _
    have hquad : 1 ≤ (k+2)^2 := Nat.succ_le_of_lt (by positivity)
    have hcubic : 1 ≤ t * (k+2)^3 := by
      have hpos : 0 < t := by omega
      exact Nat.succ_le_of_lt (by positivity)
    have hq : 2*q ≤ 34*(k+2)^2 := by dsimp [q, layerRepetitions]; nlinarith
    have hgrid : layerGrid k ≤ 128*t*(k+2) := by
      unfold layerGrid
      rw [pow_add]
      calc
        2^k * 2^6 * (k+2) ≤ (2*t) * 2^6 * (k+2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
        _ = _ := by ring
    have hforward : 2*q*layerGrid k ≤ 4352*t*(k+2)^3 :=
      (Nat.mul_le_mul hq hgrid).trans_eq (by ring)
    have hinverse : 2*q*(layerGrid k-1) ≤ 4352*t*(k+2)^3 :=
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hforward
    change 1 + 2*q ≤ 35*(k+2)^2 ∧
      2*q*(layerGrid k-1) = 2*q*(layerGrid k-1) ∧
      2*q*(layerGrid k-1) ≤ 4352*t*(k+2)^3 ∧
      1 + 2*q*layerGrid k + 2*q*(layerGrid k-1) ≤ 8705*t*(k+2)^3
    exact ⟨(Nat.add_le_add hquad hq).trans_eq (by ring), rfl, hinverse,
      (Nat.add_le_add (Nat.add_le_add hcubic hforward) hinverse).trans_eq (by ring)⟩

end Qatlib.Papers.MCMontanaro15.MonteCarlo
