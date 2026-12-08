module

public import Qatlib.Papers.BiasedEstShad24.MainResults.SharedCorrection
import Mathlib.Tactic.Ring

/-!
# Physical consumer for the shared-record correction

This consumer compares the actual mean-square error against the additive
noise expression in Appendix E. It measures both Pauli words on each
physical snapshot and exposes the residual cross term.
-/

namespace QatlibTests.BiasedShadowShared

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BiasedEstShad24.MainResults

set_option autoImplicit false
set_option warningAsError true

/-- On a physical Pauli transcript the difference from the additive noise
expression is exactly the covariance contribution divided by the shot count. -/
theorem physical_correction_cross_term (n : ℕ) (ρ : Operator (2 ^ n))
    (hρ : IsDensityOperator ρ) (u v : Fin n → Option (Fin 3)) {N : ℕ}
    (hN : 0 < N) (α : ℝ) :
    let p := tensorPauliLaw n ρ hρ
    let μu := (Matrix.trace (tensorPauliWord n u * ρ)).re
    let μv := (Matrix.trace (tensorPauliWord n v * ρ)).re
    let scoring := fun x => tensorPauliValue u x + (1 - α) * tensorPauliValue v x
    let loss := (independentSampleLaw (fun _ : Fin N => p)).expect
      (fun ω => (FinDist.avg scoring ω - (μu + μv)) ^ 2)
    let additive := (((3 : ℝ) ^ tensorPauliWeight u - μu ^ 2) +
        (1 - α) ^ 2 * ((3 : ℝ) ^ tensorPauliWeight v - μv ^ 2)) / N + α ^ 2 * μv ^ 2
    loss - additive = 2 * (1 - α) * (sparsePauliMoment ρ u v - μu * μv) / N := by
  dsimp only
  rw [shared_pauli_correction_mean_loss n ρ hρ u v hN]
  ring

end QatlibTests.BiasedShadowShared
