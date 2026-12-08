module

public import Qatlib.Papers.BiasedEstShad24.MainResults.BlochShotRisk
public import Qatlib.Papers.BiasedEstShad24.MainResults.PauliSNRBounds
import Mathlib.Tactic.NormNum

/-!
# State-loss consumer for the physical one-qubit Pauli inverse

The test invokes both the trace-square state-loss formula and its
completed square on a physical density operator. The optimized one-shot
loss specializes to four ninths at unit Bloch radius.
-/

namespace QatlibTests.BiasedShadowBloch

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BiasedEstShad24.MainResults
open scoped BigOperators ComplexOrder

set_option autoImplicit false
set_option warningAsError true

/-- At unit squared Bloch radius, rescaling the physical Pauli snapshot by
one ninth has the exact source one-shot state loss of four ninths. -/
theorem pure_bloch_one_shot_loss (ρ : Operator 2) (hρ : IsDensityOperator ρ)
    (hr : (∑ a : Fin 3,
      (Matrix.trace (tensorPauliWord 1 (fun _ : Fin 1 => some a) * ρ)).re ^ 2) = 1) :
    (independentSampleLaw (fun _ : Fin 1 => tensorPauliLaw 1 ρ hρ)).expect
      (fun ω => let Δ := shrunkenQubitSnapshot (1 / 9) (ω 0) - ρ
                (Δ * Δ).trace.re) = 4 / 9 := by
  rw [shrunken_qubit_hilbert_schmidt_risk ρ hρ]
  dsimp only
  rw [hr, bloch_quadratic_minimizer]
  norm_num

/-- For a nonzero physical one-qubit Pauli signal with positive noise,
the relative SNR gain is at least one plus two per shot. -/
theorem one_qubit_snr_gain_floor (ρ : Operator 2) (hρ : IsDensityOperator ρ)
    (a : Fin 3) {N : ℕ} (hN : 0 < N) :
    let w := fun _ : Fin 1 => some a
    let μ := (Matrix.trace (tensorPauliWord 1 w * ρ)).re
    let v := ((3 : ℝ) - μ ^ 2) / N
    let loss := shadowMeanLoss (tensorPauliLaw 1 ρ hρ) (tensorPauliValue w) N
    μ ≠ 0 → 0 < v →
      1 + 2 / (N : ℝ) ≤ (μ ^ 2 / loss (optimalBias μ v)) / (μ ^ 2 / loss 0) := by
  intro w μ v loss hμ hv
  have hw : tensorPauliWeight w = 1 := by simp [w, tensorPauliWeight]
  have hm : (Matrix.trace (tensorPauliWord 1 w * ρ)).re ≠ 0 := hμ
  have hn : 0 < (((3 : ℝ) ^ tensorPauliWeight w -
      (Matrix.trace (tensorPauliWord 1 w * ρ)).re ^ 2) / N) := by
    rw [hw, pow_one]
    exact hv
  have hnumber : (3 : ℝ) - 1 = 2 := by norm_num
  simpa [μ, loss, v, hw, hnumber] using pauli_relative_snr_gain_lower_bound 1 ρ hρ w hN hm hn

end QatlibTests.BiasedShadowBloch
