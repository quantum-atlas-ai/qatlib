/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-copy Pauli magnitude estimation

[InfoLearnHKP21], Appendix E.2, Eqs. (E8)–(E15)
([arXiv:2101.02464v2](https://arxiv.org/abs/2101.02464v2)).
The two-copy spectral readout has second-moment signal. For independent
bounded readouts, clipping at zero and taking the square root yields
the quartic precision dependence of the magnitude estimate.
-/

@[expose] public section

open scoped BigOperators Kronecker
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

namespace Qatlib.Papers.InfoLearnHKP21.RiskModels

/-- The spectral weights of the tensor-square observable, evaluated on two
copies, have mean equal to the square of the single-copy expectation.
The projectors of a Bell measurement supply the spectral resolution. -/
theorem two_copy_expectation {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (P ρ : Matrix ι ι ℂ) (B : Ω → Matrix (ι × ι) (ι × ι) ℂ) (χ : Ω → ℂ)
    (hresolution : ∑ s, B s = 1)
    (hdiagonal : ∀ s, (P ⊗ₖ P) * B s = χ s • B s) :
    (∑ s, χ s * (B s * (ρ ⊗ₖ ρ)).trace) = (P * ρ).trace ^ 2 := by
  have hspec : ∑ s, χ s • B s = P ⊗ₖ P := by
    simp_rw [← hdiagonal, ← Finset.mul_sum, hresolution, mul_one]
  calc
    _ = ((∑ s, χ s • B s) * (ρ ⊗ₖ ρ)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = ((P * ρ) ⊗ₖ (P * ρ)).trace := by rw [hspec, Matrix.mul_kronecker_mul]
    _ = _ := by rw [Matrix.trace_kronecker, pow_two]

/-- The clipped square-root estimator maps squared-signal error at most
`ε ^ 2` to magnitude error at most `ε`, including negative raw estimates. -/
theorem clipped_sqrt_error (x y ε : ℝ) (hε : 0 ≤ ε) (h : |y - x ^ 2| ≤ ε ^ 2) :
    abs (Real.sqrt (max 0 y) - |x|) ≤ ε := by
  let a := Real.sqrt (max 0 y)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hx : 0 ≤ |x| := abs_nonneg _
  have hsq : a ^ 2 = max 0 y := Real.sq_sqrt (le_max_left _ _)
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hl : -(ε ^ 2) ≤ a ^ 2 - |x| ^ 2 := by
    rw [hsq, hx2]
    linarith [(abs_le.mp h).1, le_max_right (0 : ℝ) y]
  have hu : a ^ 2 - |x| ^ 2 ≤ ε ^ 2 := by
    rw [hsq, hx2]
    apply sub_le_iff_le_add.mpr
    exact max_le (by positivity) (by linarith [(abs_le.mp h).2])
  change abs (a - |x|) ≤ ε
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra! hbad
    have hdiff : 0 < |x| - a - ε := by linarith
    have hsum : 0 < |x| + a + ε := by linarith
    nlinarith [mul_pos hdiff hsum, mul_nonneg ha hε]
  · by_contra! hbad
    have hdiff : 0 < a - |x| - ε := by linarith
    have hsum : 0 < a + |x| + ε := by linarith
    nlinarith [mul_pos hdiff hsum, mul_nonneg hx hε]

/-- Independent Bell scores in `[-1,1]` with squared mean signal yield a
magnitude estimator whose failure mass has a quartic precision exponent. -/
theorem magnitude_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinDist Ω) (score : Ω → ℝ) (x ε : ℝ) (hε : 0 < ε)
    (hrange : ∀ z, score z ∈ Set.Icc (-1) 1) (hmean : P.expect score = x ^ 2)
    {N : ℕ} (hN : 0 < N) :
    eventMass (independent (I := Fin N) (fun _ => P))
        (fun ω => ε < abs (Real.sqrt (max 0 ((∑ i, score (ω i)) / N)) - abs x)) ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 4 / 2) := by
  classical
  let w : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
  let f : Fin N → Ω → ℝ := fun _ => score
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hden : (∑ i : Fin N, (w i) ^ 2 * ((1 : ℝ) - (-1)) ^ 2) = 4 / (N : ℝ) := by
    simp [w]
    field_simp
    ring
  have hcenter :
      (independent (I := Fin N) (fun _ => P)).expect (weightedSum w f) = x ^ 2 := by
    rw [independent_weighted_expectation]
    simp [w, f, hmean, hNreal.ne']
  have haverage (ω : Fin N → Ω) :
      weightedSum w f ω = (∑ i, score (ω i)) / N := by
    simp [weightedSum, w, f, ← Finset.mul_sum, div_eq_inv_mul]
  have ht := independent_weighted_hoeffding (fun _ : Fin N => P) w f
    (fun _ => -1) (fun _ => 1) (ε ^ 2) (by intro; norm_num) (fun _ => hrange)
    (by positivity) (by rw [hden]; positivity)
  rw [hcenter, hden] at ht
  have hexp : -2 * (ε ^ 2) ^ 2 / (4 / (N : ℝ)) = -(N : ℝ) * ε ^ 4 / 2 := by
    field_simp
    ring
  rw [hexp] at ht
  refine (eventMass_mono _ _ _ ?_).trans ht
  intro ω hbad
  rw [haverage]
  by_contra! hgood
  exact (not_lt_of_ge (clipped_sqrt_error x _ ε hε.le hgood.le)) hbad

end Qatlib.Papers.InfoLearnHKP21.RiskModels
