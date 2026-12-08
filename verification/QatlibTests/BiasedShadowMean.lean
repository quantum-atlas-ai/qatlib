module

public import Qatlib.Papers.BiasedEstShad24.MainResults.OracleConsistency

/-!
# Testing rescaling on the physical Pauli record law

An ordinary consumer runs the risk comparison on the tensor Pauli Born law
for any density operator. It also checks the zero-signal endpoint.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.BiasedShadowMean

open Filter
open scoped Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BiasedEstShad24.MainResults

/-- The minimizing factor for an actual Pauli-word record lowers the risk
strictly and realizes the stated finite-sample value. -/
theorem physical_word_improves (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)) {N : ℕ} (hN : 0 < N) :
    let μ := (Matrix.trace (tensorPauliWord n w * ρ)).re
    let v := (((3 : ℝ) ^ tensorPauliWeight w - μ ^ 2) / N)
    0 < v →
      shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N (optimalBias μ v) =
        μ ^ 2 * v / (μ ^ 2 + v) ∧
      shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N (optimalBias μ v) <
        shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N 0 := by
  intro μ v hv
  have h := (optimal_bias_risk μ v hv).2.2 (optimalBias μ v)
  have hbest : shadowMeanLoss (tensorPauliLaw n ρ hρ) (tensorPauliValue w) N
      (optimalBias μ v) = μ ^ 2 * v / (μ ^ 2 + v) := by
    rw [pauli_shadow_mean_loss n ρ hρ w hN]
    exact h.2.mpr rfl
  refine ⟨hbest, ?_⟩
  rw [hbest, pauli_shadow_mean_loss n ρ hρ w hN]
  have hbase : (0 : ℝ) ^ 2 * μ ^ 2 + (1 - 0) ^ 2 * v = v := by simp
  rw [hbase]
  exact (optimal_bias_risk μ v hv).2.1

/-- With zero signal and positive noise, complete shrinkage produces a zero-loss estimate. -/
theorem zero_signal_endpoint (v : ℝ) (hv : 0 < v) :
    optimalBias 0 v = 1 ∧ (0 : ℝ) ^ 2 * v / ((0 : ℝ) ^ 2 + v) = 0 := by
  simp [optimalBias, hv.ne']

/-- On the actual Pauli Born record law the rescaled estimate converges in
mean square at nonzero signal. The oracle uses the fixed population moments. -/
theorem physical_oracle_consistent (n : ℕ) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (w : Fin n → Option (Fin 3)) (hμ : (Matrix.trace (tensorPauliWord n w * ρ)).re ≠ 0) :
    let p := tensorPauliLaw n ρ hρ
    let f := tensorPauliValue w
    Tendsto (fun N : ℕ => shadowMeanLoss p f N
        (optimalBias (p.expect f) (p.variance f / (N : ℝ)))) atTop (𝓝 0) := by
  intro p f
  apply oracle_mean_loss_tendsto_zero
  change (tensorPauliLaw n ρ hρ).expect (tensorPauliValue w) ≠ 0
  rw [(tensor_pauli_word_exact_moments n ρ hρ w).2.1]
  exact hμ

end QatlibTests.BiasedShadowMean
