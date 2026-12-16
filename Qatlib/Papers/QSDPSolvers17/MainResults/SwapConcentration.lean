/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PhyslibStates
public import Qatlib.Foundations.Information.States.TensorRegisters.SwapReadout.RegisterProjector
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QuantumInfo.Channels.Dual

/-!
# Independent SWAP readouts for signed trace estimation

Lemma 10 of [BrandaoEtAl2019], Appendix D, estimates a signed trace using two
normalized positive components. The SWAP acceptance effect on their tensor
product with the input state gives the Bernoulli parameters. The product law
models fresh copies on every trial. Weighted Hoeffding concentration gives a
uniform bound on the failure mass of the midpoint decision rule in Algorithm 6.
The model takes the component states and their trace weights as inputs and counts
readouts, without implementing coherent input access or counting gates.

[arXiv:1710.02581v3](https://arxiv.org/abs/1710.02581v3)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSDPSolvers17.MainResults.SwapConcentration

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.StateHSP24.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators ComplexOrder MatrixOrder Classical

variable {D : ℕ}

/-- The real probability of the symmetric SWAP outcome on two density matrices. -/
def swapProbability (ρ σ : Operator D) : ℝ := (1 + (Matrix.trace (σ * ρ)).re) / 2

/-- For two possibly different mixed states, measuring the symmetric SWAP effect on
their tensor product gives exactly `(1 + Re Tr(σρ)) / 2`. -/
theorem swap_probability_eq_born (ρ σ : Operator D)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (Matrix.trace (swapProjectorGen (Fin D) * TensorGate σ ρ)).re =
      swapProbability ρ σ := by
  rw [swapProjectorGen, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_add, trace_tensorGate_gen, trace_swapOpGen_tensorGate, hρ.2, hσ.2]
  simp [swapProbability, Complex.mul_re, Complex.add_re]
  ring

/-- The trace formula defines a Bernoulli parameter for a density input and a normalized
positive component. The upper endpoint uses the spectral order bound on density matrices. -/
theorem swap_probability_mem_Icc (ρ σ : Operator D) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) : swapProbability ρ σ ∈ Set.Icc 0 1 := by
  have hρle : ρ ≤ 1 := (densityOperatorEquivMState D ⟨ρ, hρ⟩).le_one
  have hlo := (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg hσ.1 hρ.1)).1
  have hhi := (Complex.nonneg_iff.mp
    (Matrix.PosSemidef.trace_mul_nonneg hσ.1 (Matrix.le_iff.mp hρle))).1
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, hσ.2, Complex.one_re] at hhi
  exact ⟨by unfold swapProbability; linarith, by unfold swapProbability; linarith⟩

/-- The signed constraint matrix with normalized positive components and trace weights
`u` and `v`. The weights can be zero. -/
def signedConstraint (σ τ : Operator D) (u v : ℝ) : Operator D := u • σ - v • τ

/-- The joint readout law for `q` fresh copies in each component, with `true`
indexing the positive component and `false` the negative component. -/
def readoutLaw (q : ℕ) (ρ σ τ : Operator D) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hτ : IsDensityOperator τ) :
    FinDist (Fin q × Bool → Bool) :=
  independent (fun i : Fin q × Bool => if i.2 then
    bernoulliLaw (swapProbability ρ σ) (swap_probability_mem_Icc ρ σ hρ hσ)
  else bernoulliLaw (swapProbability ρ τ) (swap_probability_mem_Icc ρ τ hρ hτ))

/-- The coefficient of the SWAP indicator in the signed trace estimator. -/
def readoutWeight {q : ℕ} (u v : ℝ) (i : Fin q × Bool) : ℝ :=
  (if i.2 then 2 * u else -2 * v) / q

/-- Twice the observed frequencies reweighted by the signed traces, with the SWAP
bias subtracted, as in Algorithm 6. -/
def estimate {q : ℕ} (u v : ℝ) (ω : Fin q × Bool → Bool) : ℝ :=
  weightedSum (readoutWeight u v) (fun _ b => if b then 1 else 0) ω - u + v

/-- The signed trace estimate has a two-sided error tail at most
`2 exp(-q ε² / (8 B²))` at error `ε / 2`, whenever the sum of the two nonnegative
trace weights is positive and at most `B`. -/
theorem trace_estimate_tail {q : ℕ} (hq : 0 < q) (ρ σ τ : Operator D)
    (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hτ : IsDensityOperator τ)
    {u v B ε : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v) (hB : u + v ≤ B)
    (hε : 0 < ε) :
    eventMass (readoutLaw q ρ σ τ hρ hσ hτ)
      (fun ω => ε / 2 ≤ |estimate u v ω - (Matrix.trace (signedConstraint σ τ u v * ρ)).re|)
      ≤ 2 * Real.exp (-(q : ℝ) * ε ^ 2 / (8 * B ^ 2)) := by
  let p : Fin q × Bool → FinDist Bool := fun i => if i.2 then
    bernoulliLaw (swapProbability ρ σ) (swap_probability_mem_Icc ρ σ hρ hσ)
    else bernoulliLaw (swapProbability ρ τ) (swap_probability_mem_Icc ρ τ hρ hτ)
  let w : Fin q × Bool → ℝ := readoutWeight u v
  let f : Fin q × Bool → Bool → ℝ := fun _ b => if b then 1 else 0
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbern (x : ℝ) (hx : x ∈ Set.Icc 0 1) (i : Fin q × Bool) :
      (bernoulliLaw x hx).expect (f i) = x := by
    simp [FinDist.expect, bernoulliLaw, f]
  have hmean : (independent p).expect (weightedSum w f) =
      (Matrix.trace (signedConstraint σ τ u v * ρ)).re + u - v := by
    rw [independent_weighted_expectation, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, p, w, readoutWeight, ite_true, ite_false, Bool.false_eq_true,
      hbern, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [signedConstraint, sub_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, swapProbability]
    field_simp [hq'.ne']; ring
  have hden : (∑ i : Fin q × Bool, (w i) ^ 2 * ((1 : ℝ) - 0) ^ 2) =
      4 * (u ^ 2 + v ^ 2) / q := by
    rw [Fintype.sum_prod_type]
    simp [w, readoutWeight, Finset.sum_const, nsmul_eq_mul]
    field_simp [hq'.ne']; ring
  have hsq : 0 < u ^ 2 + v ^ 2 := by
    by_cases hu0 : u = 0
    · have hv' : 0 < v := by linarith
      simpa [hu0] using sq_pos_of_pos hv'
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu0) (sq_nonneg v)
  have hbound := independent_weighted_hoeffding p w f (fun _ => 0) (fun _ => 1)
    (ε / 2) (fun _ => zero_le_one) (fun _ b => by cases b <;> norm_num [f])
    (by positivity) (by rw [hden]; positivity)
  rw [hmean, hden] at hbound
  have hdiff (ω : Fin q × Bool → Bool) :
      weightedSum w f ω - ((Matrix.trace (signedConstraint σ τ u v * ρ)).re + u - v) =
        estimate u v ω - (Matrix.trace (signedConstraint σ τ u v * ρ)).re := by
    unfold estimate
    ring

  simp only [hdiff] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hBs : 0 < B := hpos.trans_le hB
  have hsqle : u ^ 2 + v ^ 2 ≤ B ^ 2 := by
    nlinarith [mul_nonneg hu hv, mul_nonneg (sub_nonneg.mpr hB) (by linarith : 0 ≤ B + (u + v))]
  have hnum : 0 ≤ (q : ℝ) * ε ^ 2 := by positivity
  calc
    -2 * (ε / 2) ^ 2 / (4 * (u ^ 2 + v ^ 2) / ↑q)
        = -((q : ℝ) * ε ^ 2 / (8 * (u ^ 2 + v ^ 2))) := by
          field_simp [hq'.ne', hsq.ne']; ring
    _ ≤ _ := by
      rw [neg_mul, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left hnum (by positivity) (by linarith))

/-- Algorithm 6 classifies the two promised cases with error mass at most `δ` using
`q ≥ 8 B² log(2/δ) / ε²` independent trials per component. The positive decision
is made when the signed estimate exceeds `a + ε/2`. -/
theorem trace_test_error {q : ℕ} (hq : 0 < q) (ρ σ τ : Operator D)
    (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hτ : IsDensityOperator τ)
    {u v B ε δ a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    (hB : u + v ≤ B) (hε : 0 < ε) (hδ : 0 < δ)
    (hbudget : 8 * B ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ (q : ℝ)) :
    eventMass (readoutLaw q ρ σ τ hρ hσ hτ)
      (fun ω =>
        (a + ε < (Matrix.trace (signedConstraint σ τ u v * ρ)).re ∧ estimate u v ω ≤ a + ε / 2) ∨
        ((Matrix.trace (signedConstraint σ τ u v * ρ)).re ≤ a ∧ a + ε / 2 < estimate u v ω))
      ≤ δ := by
  calc
    _ ≤ eventMass (readoutLaw q ρ σ τ hρ hσ hτ)
        (fun ω => ε / 2 ≤ |estimate u v ω - (Matrix.trace (signedConstraint σ τ u v * ρ)).re|) := by
      apply eventMass_mono
      intro ω hfail
      rw [abs_eq_max_neg, le_max_iff]
      rcases hfail with h | h
      · right; linarith [h.1, h.2]
      · left; linarith [h.1, h.2]
    _ ≤ 2 * Real.exp (-(q : ℝ) * ε ^ 2 / (8 * B ^ 2)) :=
      trace_estimate_tail hq ρ σ τ hρ hσ hτ hu hv hpos hB hε
    _ ≤ δ := by
      have hBs : 0 < B := hpos.trans_le hB
      have hlog : Real.log (2 / δ) ≤ (q : ℝ) * ε ^ 2 / (8 * B ^ 2) := by
        apply (le_div_iff₀ (by positivity)).2
        have h := (div_le_iff₀ (sq_pos_of_pos hε)).mp hbudget
        linarith
      rw [neg_mul, neg_div]
      calc
        _ ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by norm_num)
        _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

end Qatlib.Papers.QSDPSolvers17.MainResults.SwapConcentration
