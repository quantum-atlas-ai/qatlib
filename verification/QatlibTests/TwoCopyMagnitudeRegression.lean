module

import Qatlib.Papers.InfoLearnHKP21.RiskModels.BellMagnitude
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Kronecker
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Papers.InfoLearnHKP21.RiskModels

example {ι Ω : Type} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (P ρ : Matrix ι ι ℂ) (B : Ω → Matrix (ι × ι) (ι × ι) ℂ) (χ : Ω → ℂ)
    (hresolution : ∑ s, B s = 1)
    (hdiagonal : ∀ s, (P ⊗ₖ P) * B s = χ s • B s) :
    (∑ s, χ s * (B s * (ρ ⊗ₖ ρ)).trace) = (P * ρ).trace ^ 2 :=
  two_copy_expectation P ρ B χ hresolution hdiagonal

example : abs (Real.sqrt (max 0 (-1 / 16 : ℝ)) - abs (-1 / 4 : ℝ)) ≤ 1 / 2 :=
  clipped_sqrt_error (-1 / 4) (-1 / 16) (1 / 2) (by norm_num) (by norm_num)

example (P : FinDist Bool) (score : Bool → ℝ)
    (hrange : ∀ b, score b ∈ Set.Icc (-1) 1) (hmean : P.expect score = 0)
    {N : ℕ} (hN : 0 < N) :
    eventMass (independent (I := Fin N) (fun _ => P))
      (fun ω => (1 / 2 : ℝ) < Real.sqrt (max 0 ((∑ i, score (ω i)) / N))) ≤
      2 * Real.exp (-(N : ℝ) / 32) := by
  have h := magnitude_tail P score 0 (1 / 2) (by norm_num) hrange (by simpa using hmean) hN
  simp only [abs_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hexp : -(N : ℝ) * (1 / 2 : ℝ) ^ 4 / 2 = -(N : ℝ) / 32 := by ring
  simpa only [hexp] using h
