/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.MatrixWeights.ApproxGibbs.TraceWeightedRegret
public import Qatlib.Concepts.Optimization.Semidefinite.SdpDuality.ConeSeparation.MatrixOptimizationInterfaces

/-!
# Conditional measurement readout for approximate Gibbs histories

A preparation instrument records a classical branch. A subsequent POVM can depend on that
record. The conditional mean is calculated from the joint Born probabilities of this composed
instrument. Operator-norm calibration of the scored POVM yields a recording-bias bound.
Applying this round by round gives a regret bound for conditional mean losses on a fixed history.

The hypotheses supply a preparation accuracy certificate on each selected positive-mass branch.
The conclusions concern conditional means. Concentration for sampled losses, the probability of
obtaining a certified history, and preparation or measurement costs are outside this model.
-/

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SdpDuality.ConeSeparation
  (payoffObservable feedforward_payoff_conditional_mean feedforward_payoff_zero)
open Qatlib.Concepts.MatrixWeights.WeightsCore (mmwState)
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceDistance)
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace Qatlib.Concepts.MatrixWeights.ApproxGibbs

variable {H O : Type*} [Fintype H] [Fintype O] [DecidableEq O] {E D : ℕ}

/-- The scored mean of the conditional Born law on a preparation branch. The formula is
totalized to zero when the probability of the branch is zero. -/
noncomputable def conditionalPayoff (I : Instrument H E D) (Λ : H → POVM O (Fin D))
    (ω : Operator E) (f : H → O → ℝ) (h : H) : ℝ :=
  ∑ o, (instrumentProb (I.feedForward fun k => Instrument.ofPOVM (Λ k)) ω ⟨h, o⟩ /
    instrumentProb I ω h) * f h o

/-- On a positive-mass branch the scored Born mean equals the actual payoff of the scored
POVM observable on the prepared conditional state. -/
theorem conditionalPayoff_eq_tracePayoff
    (I : Instrument H E D) (Λ : H → POVM O (Fin D)) (ω : Operator E)
    (hω : IsDensityOperator ω) (f : H → O → ℝ) (h : H)
    (hp : 0 < instrumentProb I ω h) :
    conditionalPayoff I Λ ω f h =
      tracePayoff (payoffObservable (Λ h) (f h)) (I.conditionalState ω h hp) :=
  feedforward_payoff_conditional_mean I Λ ω hω f h hp

/-- A branch of zero Born mass has zero unnormalized payoff in the joint law. -/
theorem zero_mass_weighted_payoff
    (I : Instrument H E D) (Λ : H → POVM O (Fin D)) (ω : Operator E)
    (hω : ω.PosSemidef) (f : H → O → ℝ) (h : H) (hp : instrumentProb I ω h = 0) :
    (∑ o, instrumentProb (I.feedForward fun k => Instrument.ofPOVM (Λ k)) ω ⟨h, o⟩ *
      f h o) = 0 :=
  feedforward_payoff_zero I Λ ω hω f h hp

/-- The difference between the conditional readout mean and the target payoff on the
prepared state is bounded by the Euclidean operator norm of the calibration error. -/
theorem abs_conditionalPayoff_sub_tracePayoff_le
    (I : Instrument H E D) (Λ : H → POVM O (Fin D)) (ω : Operator E)
    (hω : IsDensityOperator ω) (f : H → O → ℝ) (h : H)
    (hp : 0 < instrumentProb I ω h) (M : Operator D) :
    |conditionalPayoff I Λ ω f h - tracePayoff M (I.conditionalState ω h hp)| ≤
      ‖payoffObservable (Λ h) (f h) - M‖ := by
  let ρ := I.conditionalState ω h hp
  have hρ : IsDensityOperator ρ := I.isDensityOperator_conditionalState hω h hp
  have hnorm : ρ.traceNorm = 1 := by
    simpa only [hρ.2, RCLike.ofReal_re, RCLike.one_re] using
      congrArg (RCLike.re (K := ℂ)) (Matrix.PosSemidef.traceNorm_eq_trace hρ.1)
  rw [conditionalPayoff_eq_tracePayoff I Λ ω hω f h hp]
  change |tracePayoff (payoffObservable (Λ h) (f h)) ρ - tracePayoff M ρ| ≤ _
  let A := payoffObservable (Λ h) (f h) - M
  calc
    _ = |(Matrix.trace (A * ρ)).re| := by
      simp only [A, tracePayoff, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    _ ≤ ‖Matrix.trace (A * ρ)‖ := Complex.abs_re_le_norm _
    _ ≤ (A * ρ).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖A‖ * ρ.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = ‖A‖ := by rw [hnorm, mul_one]

/-- Along a history with certified positive-mass preparation branches, the sum of conditional
readout means against any density comparator satisfies the Gibbs regret bound. The additional
costs are the norm-weighted preparation errors and the per-round POVM calibration errors. -/
theorem conditional_readout_regret
    {T : ℕ} (M : ℕ → Operator D) (η : ℝ) (σ : Operator D)
    (I : ℕ → Instrument H E D) (Λ : ℕ → H → POVM O (Fin D))
    (ω : ℕ → Operator E) (f : ℕ → H → O → ℝ) (h : ℕ → H)
    (ξ ζ : ℕ → ℝ) (hD : 0 < D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hM : ∀ t < T, (M t).IsHermitian ∧ ‖M t‖ ≤ 1)
    (hσ : IsDensityOperator σ) (hω : ∀ t < T, IsDensityOperator (ω t))
    (hprep : ∀ t < T, ∃ hp : 0 < instrumentProb (I t) (ω t) (h t),
      traceDistance ((I t).conditionalState (ω t) (h t) hp) (mmwState D M η t) ≤ ξ t)
    (hcal : ∀ t < T, ‖payoffObservable (Λ t (h t)) (f t (h t)) - M t‖ ≤ ζ t) :
    (∑ t ∈ Finset.range T, conditionalPayoff (I t) (Λ t) (ω t) (f t) (h t)) -
        (∑ t ∈ Finset.range T, tracePayoff (M t) σ) ≤
      η * T + Real.log D / η + ∑ t ∈ Finset.range T, (2 * ‖M t‖ * ξ t + ζ t) := by
  classical
  let ρ (t : ℕ) : Operator D :=
    if hp : 0 < instrumentProb (I t) (ω t) (h t) then
      (I t).conditionalState (ω t) (h t) hp else σ
  refine approximate_gibbs_regret M ρ
    (fun t => conditionalPayoff (I t) (Λ t) (ω t) (f t) (h t))
    ξ ζ η σ hD hη hη1 hM hσ ?_ ?_
  · intro t ht
    obtain ⟨hp, hdist⟩ := hprep t ht
    simpa only [ρ, dite_eq_left hp] using hdist
  · intro t ht
    obtain ⟨hp, _⟩ := hprep t ht
    simpa only [ρ, dite_eq_left hp] using (abs_conditionalPayoff_sub_tracePayoff_le
      (I t) (Λ t) (ω t) (hω t ht) (f t) (h t) hp (M t)).trans (hcal t ht)

end Qatlib.Concepts.MatrixWeights.ApproxGibbs
